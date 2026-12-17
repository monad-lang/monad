/// Runtime-position USE COUNTING over the canonical de-Bruijn `Term`.
///
/// Milestone 1 of the affine-by-default viability experiment
/// (section *Design B:
/// Viability Experiment*). This module
/// decides nothing and rejects nothing: it answers "how many times does
/// each binder get used at run time?" so the experiment can size the
/// migration before any semantics change.
///
/// The judgement it implements is the design's R1: `Γ, x :ₘ A ⊢ t`
/// holds iff `Σ(x, t) ≤ m`, where `Σ` counts **runtime-position** uses.
/// Three rules make `Σ` what it is, and each is a way to get this wrong:
///
/// 1. **Branches combine by MAX, not sum.** `if c then x else x` uses
///    `x` once — only one arm runs. So does a `match` whose every arm
///    uses it once. Summing them would report every well-formed
///    two-armed match as a double use and make the whole measurement
///    meaningless.
/// 2. **Type positions count 0.** A `Term.pi`'s argument and a
///    `Term.lam`'s own annotation are compile-time positions. A variable
///    mentioned there is erased before run time and consumes nothing.
/// 3. **Binder depth must match the tree.** Crossing `lam`/`forall`/`pi`
///    adds one to the body; a `MatchCase` adds `List.length args`. Both
///    conventions are spelled out and tested in
///    [[lang/typecheck/traverse.mo]] — this module mirrors them rather
///    than re-deriving them, and the match-arm case is the one
///    `lang/typecheck/subst.mo`'s `test_match_case_binder_depth_shift`
///    exists to catch.
///
/// Not a use, deliberately:
///
/// - A **top-level def reference** is a free global, not a binder. Only
///   `Term.var` indices that resolve to a local binder are counted, and
///   a free reference carries `idx = sentinel` (-1), which no binder
///   depth ever equals.
/// - A **quoted term** (`Term.quote_`) is syntax as data. Nothing inside
///   it runs, so nothing inside it consumes.
/// - `Term.ctx` is a transparent wrapper (`term_map_children_at_depth`'s
///   own arm passes depth 0 through it) — peel, never count.
///
/// Known conservatism, recorded rather than silently assumed: a use
/// inside a closure body counts ONCE even though the closure may be
/// called many times. That is correct for an affine binder — the closure
/// owns the capture, and calling a closure does not consume its captures
/// — but it is NOT correct for a `linear` one, where a closure capturing
/// a linear value must itself be linear. That rule belongs to Milestone
/// 3 (drop points), and it is noted here because this module is where
/// someone will look for it first.
///
/// That conservatism is about a closure's CAPTURES. The closure VALUE's own
/// uses are measured separately, by `function_moves`: calling it is a read,
/// while passing, storing or returning it is a transfer, and exactly one
/// transfer is allowed. That is why higher-order code needs no
/// `Copy (A -> B)` instance — the closure is never duplicated, so its
/// captured environment is never double-owned.
use lib::types {minor_bodies,
    Similar,
    Attribute, Binder, Con, DebugName, FieldPattern, Identifier, InductConstructor, Inductive,
    Literal, Location, MatchCase, ModulePath, Multiplicity, NamePath, Native, Param, Scope,
    ScopeData, SortLevel, StructLitField, Term, Visibility, binder_anon, binder_binder,
    binder_explicit, binder_is_explicit, binder_mult, binder_name, binder_named,
    binder_named_mult, has_attr, name_map_insert, name_map_values, show_identifier,
    show_name_path, term_peel,
}
use init::string {String.ends_with}
use lib::scope {
    find_constructor_in_inductive, scope_data_empty, scope_find_all_inductives_by_constructor,
    scope_find_def_return_type, scope_globals,
}
use lib::typecheck::type_kinds {TypeKinds, kind_head_name, last_segment, mentions_linear_or_proof, type_kinds_empty}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::map {HashMap}
use std::list {}

// ─── Use counting ──────────────────────────────────────────────────

/// Larger of two counts. Branch combination needs one at every
/// `if_`/`match_` node, so it lives here rather than in `init.math`
/// (`I64.max`), which this module has no reason to pull in.
def i64_max (a : I64) (b : I64) : I64 := if I64.lt a b then b else a

/// Runtime-position uses of the de-Bruijn index `target` inside `t`.
///
/// `target` is relative to `t`: pass 0 for the variable a `lam` has just
/// bound when walking its body. Crossing a binder shifts the target up
/// by that binder's width, which is why the recursive calls below add
/// rather than the callers subtracting.
#[partial]
def uses_of (target : I64) (t : Term) : I64 :=
    match t {
        Term.var idx _dbg => if I64.beq idx target then 1 else 0,
        // Macro references are resolved in a separate namespace at
        // expansion time and never via de-Bruijn lookup (see
        // `Term.var_macro`'s own doc comment in lang/types.mo), so one
        // can never BE the binder we are counting.
        Term.var_macro _idx _dbg => 0,
        // The annotation is a type position (rule 2); only the body is
        // run-time, and it sits one binder deeper (rule 3).
        Term.lam _b _typ body => uses_of (target + 1) body,
        // An implicit-binder `pi` (the former `forall`) still binds a
        // variable its body may mention at run time (macro/level
        // machinery aside, the body of a `binder`-info pi is walked like
        // the old forall's body was). An explicit-binder `pi` is a
        // function TYPE, entirely compile-time: both halves are type
        // positions, so the whole node contributes nothing.
        Term.pi b _arg ret =>
            if Bool.not (binder_is_explicit b) then uses_of (target + 1) ret else 0,
        Term.app callee arg => uses_of target callee + uses_of target arg,
        Term.lit value => uses_of_literal target value,
        Term.ntv n => uses_of_native target n,
        Term.con c => uses_of_con target c,
        Term.sort _level => 0,
        Term.hole => 0,
        Term.quote_ _inner => 0,
        Term.ctx _loc inner => uses_of target inner,
        // A cubical primitive's arguments all run, so they SUM -- same
        // rule as `uses_of_con`/`uses_of_native`'s `Option Term` args.
        Term.cubical c => match c { { prim := _, args := args } => uses_of_terms target args },
        // The scrutinee always runs (SUM, like `Literal.match_`'s own
        // scrutinee); exactly one minor fires, picked by the scrutinee's
        // constructor (MAX, Rule 1, like `uses_of_cases`). `motive`/
        // `params` are type positions -- not walked, same as a `pi`
        // domain.
        Term.elim e =>
            match e {
                { inductive := _, levels := _, params := _, indices := _,
                    motive := _, minors := minors, scrutinee := scrutinee } =>
                        uses_of target scrutinee + uses_of_minors target (minor_bodies minors),
            },
        // A projection's target is evaluated; `ctor`/`idx` are data.
        Term.proj _ctor _idx inner => uses_of target inner,
    }

/// Max over minors, not sum -- same Rule 1 as `uses_of_cases`: exactly one
/// minor fires at runtime, the one the scrutinee's constructor picks.
#[partial]
def uses_of_minors (target : I64) (ts : List Term) : I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest => i64_max (uses_of target t) (uses_of_minors target rest),
    }

/// Plain-`List Term` SUM for `Term.cubical`'s `args` -- `Con`/`Native`
/// use `uses_of_opt_args` because their own `args : List (Option Term)`.
#[partial]
def uses_of_terms (target : I64) (ts : List Term) : I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest => uses_of target t + uses_of_terms target rest,
    }

#[partial]
def uses_of_literal (target : I64) (l : Literal) : I64 :=
    match l {
        Literal.str _v => 0,
        Literal.char _v => 0,
        Literal.num _n _suf => 0,
        Literal.flt _t _suf => 0,
        // The condition always runs; exactly one branch does. Rule 1.
        Literal.if_ cond then_ else_ =>
            uses_of target cond + i64_max (uses_of target then_) (uses_of target else_),
        // The scrutinee always runs; exactly one arm does. Rule 1.
        Literal.match_ scrut cases =>
            uses_of target scrut + uses_of_cases target cases,
        // `type_name` is the literal's ascribed TYPE -- a type position.
        Literal.struct_lit fields _type_name => uses_of_fields target fields,
        Literal.struct_update base fields =>
            uses_of target base + uses_of_fields target fields,
    }

/// Max over arms, not sum (rule 1). An empty arm list contributes 0,
/// which is also the identity this fold needs.
#[partial]
def uses_of_cases (target : I64) (cases : List MatchCase) : I64 :=
    match cases {
        List.empty => 0,
        List.cons c rest => i64_max (uses_of_case target c) (uses_of_cases target rest),
    }

/// An arm's own pattern bindings bind over its body, so the body sits
/// `List.length args` binders deeper than the `Literal.match_` node --
/// the same adjustment `match_case_map_children_at_depth` makes.
#[partial]
def uses_of_case (target : I64) (c : MatchCase) : I64 :=
    match c {
        MatchCase.mk _name args body _fp _typ_name => uses_of (target + List.length args) body,
    }

/// Struct-literal field values all run, so they SUM.
#[partial]
def uses_of_fields (target : I64) (fields : List StructLitField) : I64 :=
    match fields {
        List.empty => 0,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value => uses_of target value + uses_of_fields target rest,
            },
    }

#[partial]
def uses_of_con (target : I64) (c : Con) : I64 :=
    match c {
        Con.mk _name _typ_name _num_args args => uses_of_opt_args target args,
    }

#[partial]
def uses_of_native (target : I64) (n : Native) : I64 :=
    match n {
        Native.mk _native_name _num_args args => uses_of_opt_args target args,
    }

/// A constructor's/native's argument slots are `Option Term` -- an
/// unsaturated slot (`Option.none`) has no term to use anything.
#[partial]
def uses_of_opt_args (target : I64) (args : List (Option Term)) : I64 :=
    match args {
        List.empty => 0,
        List.cons a rest =>
            match a {
                Option.some t => uses_of target t + uses_of_opt_args target rest,
                Option.none => uses_of_opt_args target rest,
            },
    }

// ─── Closure captures ──────────────────────────────────────────────
//
// A binder used under a nested `Term.lam` is CAPTURED. The counter above
// treats it as one use, which is right for the source text but not for
// the run time: a closure body may run many times, and with eager fibers
// it may run on another OS thread. A linear or proof value may not be
// captured (view-types P10); `view_rules.mo` rejects one that is.
//
// Only `Term.lam` increases capture-ness. A match arm's binders and an
// implicit `pi` shift the de-Bruijn target like any other binder, but
// they are not closures -- using an outer value directly inside a match
// arm is an ordinary use.

#[partial]
pub def captured_uses_of (target : I64) (t : Term) : I64 :=
    captured_uses_of_with_free 0 target t

/// `free` is the number of leading `Term.lam` binders in `t` that are still
/// the def's own parameter chain, not closures. A def parameter's body
/// starts with its remaining sibling parameters; those lambdas must not
/// count as captures (see `collect_binder_uses_with_params`).
#[partial]
pub def captured_uses_of_with_free (free : I64) (target : I64) (t : Term) : I64 :=
    captured_uses_go free target false t

#[partial]
def captured_uses_go (free : I64) (target : I64) (inside : Bool) (t : Term) : I64 :=
    match t {
        Term.var idx _dbg => if inside && I64.beq idx target then 1 else 0,
        Term.var_macro _idx _dbg => 0,
        // Crossing a lambda shifts the target. It is a CAPTURE only when
        // it is not one of the def's remaining parameter binders.
        Term.lam _b _typ body =>
            if I64.gt free 0
            then captured_uses_go (free - 1) (target + 1) inside body
            else captured_uses_go 0 (target + 1) true body,
        // An implicit pi is a type-level binder; it shifts the target but
        // is not a closure.
        Term.pi b _arg ret =>
            if Bool.not (binder_is_explicit b)
            then captured_uses_go free (target + 1) inside ret
            else 0,
        Term.app callee arg =>
            captured_uses_go (apply_free free callee) target inside callee
                + captured_uses_go (bind_free free callee arg) target inside arg,
        Term.lit value => captured_uses_literal free target inside value,
        Term.ntv n => captured_uses_native free target inside n,
        Term.con c => captured_uses_con free target inside c,
        Term.sort _level => 0,
        Term.hole => 0,
        Term.quote_ _inner => 0,
        Term.ctx _loc inner => captured_uses_go free target inside inner,
        Term.cubical c => match c { { prim := _, args := args } => captured_uses_terms free target inside args },
        Term.elim e =>
            match e {
                { inductive := _, levels := _, params := _, indices := _,
                    motive := _, minors := minors, scrutinee := scrutinee } =>
                        captured_uses_go free target inside scrutinee
                            + captured_uses_minors free target inside (minor_bodies minors),
            },
        // A projection does not bind, so the target keeps the same index.
        Term.proj _ctor _idx inner => captured_uses_go free target inside inner,
    }

#[partial]
def captured_uses_minors (free : I64) (target : I64) (inside : Bool) (ts : List Term) : I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest =>
            i64_max (captured_uses_go free target inside t) (captured_uses_minors free target inside rest),
    }

#[partial]
def captured_uses_terms (free : I64) (target : I64) (inside : Bool) (ts : List Term) : I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest =>
            captured_uses_go free target inside t + captured_uses_terms free target inside rest,
    }

#[partial]
def captured_uses_literal (free : I64) (target : I64) (inside : Bool) (l : Literal) : I64 :=
    match l {
        Literal.str _v => 0,
        Literal.char _v => 0,
        Literal.num _n _suf => 0,
        Literal.flt _t _suf => 0,
        Literal.if_ cond then_ else_ =>
            captured_uses_go free target inside cond
                + i64_max (captured_uses_go free target inside then_)
                    (captured_uses_go free target inside else_),
        Literal.match_ scrut cases =>
            captured_uses_go free target inside scrut + captured_uses_cases free target inside cases,
        Literal.struct_lit fields _type_name => captured_uses_fields free target inside fields,
        Literal.struct_update base fields =>
            captured_uses_go free target inside base + captured_uses_fields free target inside fields,
    }

#[partial]
def captured_uses_cases (free : I64) (target : I64) (inside : Bool) (cases : List MatchCase) : I64 :=
    match cases {
        List.empty => 0,
        List.cons c rest =>
            i64_max (captured_uses_case free target inside c) (captured_uses_cases free target inside rest),
    }

#[partial]
def captured_uses_case (free : I64) (target : I64) (inside : Bool) (c : MatchCase) : I64 :=
    match c {
        // A match arm's binders are not a closure: shift the target but
        // keep `inside` as it was.
        MatchCase.mk _name args body _fp _typ_name =>
            captured_uses_go free (target + List.length args) inside body,
    }

#[partial]
def captured_uses_fields (free : I64) (target : I64) (inside : Bool) (fields : List StructLitField) : I64 :=
    match fields {
        List.empty => 0,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value =>
                    captured_uses_go free target inside value + captured_uses_fields free target inside rest,
            },
    }

#[partial]
def captured_uses_con (free : I64) (target : I64) (inside : Bool) (c : Con) : I64 :=
    match c {
        Con.mk _name _typ_name _num_args args => captured_uses_opt_args free target inside args,
    }

#[partial]
def captured_uses_native (free : I64) (target : I64) (inside : Bool) (n : Native) : I64 :=
    match n {
        Native.mk _native_name _num_args args => captured_uses_opt_args free target inside args,
    }

#[partial]
def captured_uses_opt_args (free : I64) (target : I64) (inside : Bool) (args : List (Option Term)) : I64 :=
    match args {
        List.empty => 0,
        List.cons a rest =>
            match a {
                Option.some t => captured_uses_go free target inside t + captured_uses_opt_args free target inside rest,
                Option.none => captured_uses_opt_args free target inside rest,
            },
    }

// ─── Owning vs borrowing uses ──────────────────────────────────────
//
// M1 said 11.3% of binders are used more than once, and that those
// concentrate in `String`, `List`, `Term` and `ModulePath` -- heap types
// Design B's Copy policy says can never be Copy. That decided the gate
// in favour of borrows. This section measures what borrows would
// actually buy, which is the question the gate raised and did not
// answer.
//
// The distinction: a use that only READS a value can be a borrow (the
// owner is not moved, so it does not count against Σ). A use that takes
// OWNERSHIP -- storing the value into a constructor, or being the value
// a scope produces -- genuinely moves it. Under affine-plus-borrows a
// binder can afford **one** owning use and any number of reads. Two
// owning uses need real duplication: `Copy`, `Clone`, or a rewrite.
//
// So `owning_uses ≤ 1` is the borrowable set, and `owning_uses ≥ 2` is
// the irreducible migration cost.
//
// **This bound is optimistic, and in the opposite direction from the
// report's Copy approximation** -- stated plainly because the two
// bracket the truth rather than agreeing. An argument passed to a
// function is counted as a read, but it is only really a borrow if the
// callee does not retain it; a callee that stores its argument makes
// that an owning use in disguise. Telling those apart is
// interprocedural, which this is not. So: Copy-only is the pessimistic
// bound, borrows-work-for-all-reads is the optimistic one, and the real
// cost sits between them.

/// Where a use of a binder sits, which is what says whether it could be
/// a borrow.
pub type UsePos {
    /// Callee of an application -- calling a closure reads it.
    up_app_head,
    /// Argument of an ordinary (non-constructor) application. A read
    /// **if** the callee does not retain it; see the caveat above. For a
    /// FUNCTION-typed binder this is a MOVE: passing a closure on hands
    /// the callee its captured environment (`function_moves`).
    up_app_arg,
    /// Direct argument of a `Shared.of` call — a borrow, never a move,
    /// whatever the binder's type: the handle names the payload again
    /// rather than transferring it.
    up_shared_arg,
    /// Scrutinee of a `match`, or an `if`'s condition. Always a read:
    /// matching inspects a value, it does not consume it.
    up_scrutinee,
    /// Stored into a constructor, a struct literal, or a struct update.
    /// An OWNING use -- the value outlives the expression.
    up_con_field,
    /// The value a scope produces: a bare body, a branch result, a
    /// match arm's result. An OWNING use -- it is moved out.
    up_value,
}

/// Owning uses of `target` in `t` — the `up_con_field` and `up_value`
/// ones. `0` or `1` means the binder is borrowable as written.
#[partial]
pub def owning_uses (ctors : HashMap String Bool) (borrows : HashMap String Bool) (target : I64) (t : Term) : I64 :=
    owning_at ctors borrows UsePos.up_value target t

/// Owning uses of `target` in position `ctx`, under the DATA notion of a
/// call argument (a read — the callee may borrow it). The function-typed
/// variant is `function_moves`, which counts an argument as a transfer;
/// `dropck.mo` and every other data caller use this one.
#[partial]
pub def owning_at (ctors : HashMap String Bool) (borrows : HashMap String Bool) (ctx : UsePos) (target : I64) (t : Term) : I64 :=
    owning_at_mode ctors borrows false ctx target t

/// Moves of a FUNCTION-typed binder. Calling it (`up_app_head`) and
/// matching on it are reads; passing it on (`up_app_arg`), storing it
/// (`up_con_field`) or producing it as a value (`up_value`) transfers the
/// closure, and exactly one transfer is allowed. This is why function
/// values need no `Copy (A -> B)`: `List.map f tail` calls `f` and passes
/// it on once, and the closure is never duplicated — so its captured
/// environment is never double-owned.
#[partial]
pub def function_moves (ctors : HashMap String Bool) (borrows : HashMap String Bool) (target : I64) (t : Term) : I64 :=
    owning_at_mode ctors borrows true UsePos.up_value target t

/// A binder whose type is a function: an explicit `pi`. Implicit (`{}`)
/// binders are type variables, never runtime function values.
pub def typ_is_function (t : Term) : Bool :=
    match t {
        Term.pi b _arg _ret => binder_is_explicit b,
        Term.ctx _loc inner => typ_is_function inner,
        _ => false,
    }

/// Does this binder's declared type make it a **view**, rather than the
/// `Shared.get`-provenance walk above?
///
/// This is Phase E of `plans/type-system/view-projection.md` §7: the
/// extent rule is a CONSUMING-OP GUARD on the owner, and to enforce it the
/// checker has to know which binders are views. Provenance (`expr_is_view`)
/// died with `Shared.get` — `Shared` no longer hands a payload out at all —
/// but a `View A` is now a real type in scope, so the question "is this
/// binder a view?" is a TYPE TEST, which is strictly simpler than the name
/// test it replaces and robust to renaming.
///
/// `View`/`MutView` are `#[linear]`/`#[opaque]` in `init/src/view.mo`, so
/// `is_view_type` keys on the head name. `kind_head_name` already peels
/// `ctx` and application spines, so `View A` (a `Term.app`) resolves.
///
/// The `TypeKinds` sets do not carry `View`, because it is not linear or
/// proof; the head-name test is therefore spelled against the shared name
/// set's sibling, `view_name_set`, which `usage.mo` builds once and threads
/// alongside `ctors`/`borrows`.
pub def is_view_type (views : HashMap String Bool) (t : Term) : Bool :=
    match kind_head_name t {
        Option.some n => str_map_member n views,
        Option.none => false,
    }

/// Is `name` a key of `set`? (`HashMap String Bool` is the shape
/// `str_map_insert` builds for `ctors`/`borrows`; this is the membership
/// read they already use, factored out so `is_view_type` does not repeat
/// the `Option` dance.)
pub def str_map_member (name : String) (set : HashMap String Bool) : Bool :=
    match str_map_lookup name set {
        Option.some _ => true,
        Option.none => false,
    }

/// The head of an application spine, peeled of `ctx` wrappers.
///
/// Needed because a multi-argument constructor is CURRIED: `List.cons x
/// xs` is `app (app List.cons x) xs`, so its arguments arrive at
/// `Term.app`, not at `Term.con`'s own `args`. Classifying those as
/// ordinary call arguments would count an owning store into a cons cell
/// as a read, which is exactly the direction that would flatter the
/// design.
#[partial]
def app_spine_head (t : Term) : Term :=
    match t {
        Term.app callee _arg => app_spine_head callee,
        Term.ctx _loc inner => app_spine_head inner,
        _ => t,
    }

/// The set of names that refer to a constructor, for
/// `head_is_ctor`. Built once per report run and threaded down.
///
/// **This exists because testing for `Term.con` does not work.** A probe
/// over the compiler's own elaborated closure found 44,609 application
/// nodes, of which **zero** had a `Term.con` spine head, against 19,738
/// with a dotted name — elaboration leaves a constructor reference as an
/// ordinary named `Term.var` (there are only 212 `Term.con` nodes in the
/// whole tree). A `Term.con` test therefore never fires, and every
/// constructor store silently reads as a call argument. That produced a
/// "99.9% of over-uses are borrowable" figure which was an artifact of
/// the blind classifier, not a property of the corpus.
///
/// A dotted-name test alone would be just as wrong in the other
/// direction: most of those 19,738 heads are ordinary qualified calls
/// (`String.concat`, `List.map`), not constructors. So the names are
/// resolved against the real inductives in scope.
///
/// Each constructor goes in twice: under its bare name (`cons`) and
/// under its rendered path (`List.cons`), so a head resolves whichever
/// spelling its `DebugName` carries.
pub def ctor_name_set (s : Scope) : HashMap String Bool :=
    let sd : ScopeData := scope_globals s in
    ctor_names_from_inds (name_map_values sd.inductives) str_map_empty

/// The type names that make a binder a **view**: `opaque_rules.mo`'s
/// `#[shared]`-style marker is gone, so this resolves the two view types by
/// their declared attributes in scope rather than by spelling.
///
/// A type counts when it is `#[linear]` AND its head name ends in `View` —
/// that is exactly `View`/`MutView` (`init/src/view.mo`), and keying on the
/// ATTRIBUTE as well as the name is what keeps a user type called
/// `Overview` out of it. The set holds every spelling a reference can
/// render with, the same bare/dotted pair `ctor_name_set` registers.
///
/// Phase E of `plans/type-system/view-projection.md` §7: this set is what
/// lets `is_view_type` answer "is this binder a view?" by TYPE, which is
/// what the extent rule (a consuming-op guard on the owner) needs now that
/// the `Shared.get` provenance walk has no subject.
pub def view_name_set (s : Scope) : HashMap String Bool :=
    let sd : ScopeData := scope_globals s in
    view_names_from_inds (name_map_values sd.inductives) str_map_empty

#[partial]
def view_names_from_inds (inds : List Inductive) (acc : HashMap String Bool) : HashMap String Bool :=
    match inds {
        List.empty => acc,
        List.cons ind rest =>
            match ind {
                Inductive.mk name _params _typ _ctors attrs _vis =>
                    let bare : String := last_type_segment name.segments in
                    let full : String := show_name_path name in
                    if inductive_is_view attrs bare
                    then view_names_from_inds rest
                        (str_map_insert full true (str_map_insert bare true acc))
                    else view_names_from_inds rest acc,
            },
    }

/// The unqualified spelling of a type's path, as a `String` (`View` out of
/// `init.view.View`). A local `String` walk rather than `last_segment`,
/// which answers an `Identifier`.
#[partial]
def last_type_segment (segs : List Identifier) : String :=
    match segs {
        List.empty => "",
        List.cons x rest =>
            match rest {
                List.empty => show_identifier x,
                List.cons _ _ => last_type_segment rest,
            },
    }

/// A name that names a view, AND the attribute that keeps a user's type out
/// of the set.
///
/// The name half is `View`/`MutView`. The attribute half is `#[opaque]`, not
/// `#[linear]`: a `View` is `Copy` and so is deliberately NOT linear (M6 —
/// many read views may coexist), while `MutView` carries both. `#[opaque]`
/// is the one both share, and it is also what makes the name test
/// meaningful — a `View` is opaque precisely because its payload may not be
/// extracted.
def inductive_is_view (attrs : List Attribute) (name : String) : Bool :=
    has_attr (Identifier.id "opaque") attrs && String.ends_with name "View"

#[partial]
def ctor_names_from_inds (inds : List Inductive) (acc : HashMap String Bool) : HashMap String Bool :=
    match inds {
        List.empty => acc,
        List.cons ind rest =>
            match ind {
                Inductive.mk name _params _typ ctors _attrs _vis =>
                    ctor_names_from_inds rest (ctor_names_from_ctors (show_name_path name) ctors acc),
            },
    }

/// Registers every spelling a real reference can render with: the ctor's
/// own full path, its bare segment, and `<Inductive>.<ctor>` — the
/// type-qualified form a dotted reference actually carries in an
/// elaborated term (`Shared.of`, `Pair.pair`). Registering the dotted
/// spellings here is what lets `name_is_ctor` match EXACTLY (no
/// last-segment fallback): `Path.of` — a def on std/path.mo's `Path`, not
/// any inductive's ctor — then misses, instead of inheriting whatever
/// unrelated type happens to declare a bare `of`.
#[partial]
def ctor_names_from_ctors (ind_name : String) (ctors : List InductConstructor) (acc : HashMap String Bool) : HashMap String Bool :=
    match ctors {
        List.empty => acc,
        List.cons c rest =>
            match c {
                InductConstructor.mk name _params _typ =>
                    let full : String := show_name_path name in
                    let bare : String := last_dotted_segment full in
                    let with_full : HashMap String Bool :=
                        str_map_insert (String.concat (String.concat ind_name ".") bare) true
                            (str_map_insert full true acc) in
                    ctor_names_from_ctors ind_name rest (str_map_insert bare true with_full),
            },
    }

/// `"List.cons"` -> `"cons"`; a name with no dot is returned unchanged.
/// Mirrors `lang/typecheck/infer.mo`'s own `last_dotted_segment_go`,
/// which is not exported.
def last_dotted_segment (s : String) : String :=
    last_dotted_segment_go s (String.length s - 1)

#[terminating]
def last_dotted_segment_go (s : String) (idx : I64) : String :=
    if I64.lt idx 0 then s
    else
        match (String.get s idx : Option U8) {
            Option.none => s,
            Option.some byte_val =>
                if U8.beq byte_val 46u8 then // '.' is ASCII 46
                    // `String.drop`, not `String.slice`: slice's second
                    // argument is a LENGTH, not an end index, and the
                    // existing call sites that pass an end index only
                    // survive because over-reads get clamped.
                    String.drop (idx + 1) s
                else last_dotted_segment_go s (idx - 1),
        }

/// Is this spine head a list literal's `cons`? `[a, b]` desugars to
/// `FromListLiteral.cons a (FromListLiteral.cons b FromListLiteral.empty)`
/// (`parser.mo`'s `build_list_literal`), which inside-out resolution may
/// rewrite to the promoted instance method `FromListLiteral_<Carrier>_cons`.
/// It is a class-method call, not a constructor, but every instance's
/// `cons` builds a collection that holds both arguments -- so they are
/// owning stores. Classifying them as call arguments let `[v]` store a
/// borrowed view unchecked, while `List.cons v List.empty` was rejected.
///
/// Matched on the final dotted segment's two distinctive spellings, not a
/// bare `cons`: `List.cons` is already a constructor, and an unrelated
/// `Foo.cons` def must stay a call.
def head_is_list_literal_cons (t : Term) : Bool :=
    match t {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => name_is_list_literal_cons (show_identifier id),
                DebugName.unnamed => false,
            },
        Term.ctx _loc inner => head_is_list_literal_cons inner,
        _ => false,
    }

def name_is_list_literal_cons (nm : String) : Bool :=
    let seg : String := last_dotted_segment nm in
    String.beq nm "FromListLiteral.cons"
        || String.ends_with nm ".FromListLiteral.cons"
        || (String.starts_with "FromListLiteral_" seg && String.ends_with seg "_cons")

/// Is this spine head a constructor, so its arguments are owning stores
/// rather than call arguments? Checks the rendered `DebugName` against
/// `ctors` exactly — the set holds the bare, full, and type-qualified
/// spellings (`name_is_ctor`'s own doc comment says why exact).
def head_is_ctor (ctors : HashMap String Bool) (t : Term) : Bool :=
    match t {
        Term.con _c => true,
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => name_is_ctor ctors (show_identifier id),
                DebugName.unnamed => false,
            },
        _ => false,
    }

/// Exact match against the ctor set, with NO last-dotted-segment
/// fallback — the same discipline as `name_is_shared` below. The set
/// itself carries the dotted spellings a real qualified reference can
/// render with (`Ind.ctor`, registered by `ctor_names_from_ctors` from
/// the inductive's own name), so no fallback is needed to match those.
/// Fail-open here classifies a non-constructor head as a store:
/// `Path.of` (a def on `std/path.mo`'s `Path`) would strip to `of`,
/// inherit `Shared`'s bare `of`, and report a binder read once and
/// handed to `Path.of` once as `value_used_after_move` — the one
/// diagnostic that says a borrow cannot fix it, when a borrow is
/// exactly the fix.
def name_is_ctor (ctors : HashMap String Bool) (nm : String) : Bool :=
    match str_map_lookup nm ctors {
        Option.some _ => true,
        Option.none => false,
    }

/// Exact match against the shared-name set, with NO last-dotted-segment
/// fallback. A dotted spelling the set does not hold verbatim is not a
/// shared reference: `Path.of` (a def on `std/path.mo`'s `Path`, not a
/// constructor at all, so `shared_name_set`'s sole-`of`-inductive guard
/// never sees it) would strip to `of` and excuse a real over-use as a
/// shared read. Missing a real shared reference costs one advisory
/// `copy_required`, which is the cheap direction.
/// RETIRED (2026-12-11): `Shared` is no longer `#[shared]`, and `Shared.of` /
/// `Shared.get` no longer exist, so the borrowed-view exemption has no subject.
/// Always `false` -- a call is a USE. Kept while the machinery it backs is
/// removed from `affine.mo`; see plans/type-system/view-migration-state.md.
def name_is_shared (_names : HashMap String Bool) (_nm : String) : Bool := false

/// Real identity for `Shared.of` (`init/src/shared.mo`), not a bare string
/// match: `shared_name_set` below resolves the ONE `#[shared]` inductive in
/// scope, so a future type that also declares a bare `of` constructor is no
/// longer misclassified as a shared read. Matched exactly (see
/// `name_is_shared` above), against a set built once by the caller.
def head_is_shared_of (shareds : HashMap String Bool) (t : Term) : Bool :=
    match t {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id =>
                    let nm : String := show_identifier id in
                    name_is_shared shareds nm && Bool.not (String.ends_with nm ".get"),
                DebugName.unnamed => false,
            },
        _ => false,
    }

/// Real identity for `Shared.get`, the projection whose result is a
/// borrowed view. Same exact-match discipline; the `.get` spelling is
/// derived by `shared_name_set` from the same `#[shared]` declaration.
def head_is_shared_get (shareds : HashMap String Bool) (t : Term) : Bool :=
    match t {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id =>
                    let nm : String := show_identifier id in
                    name_is_shared shareds nm && String.ends_with nm ".get",
                DebugName.unnamed => false,
            },
        _ => false,
    }

/// The ONE inductive carrying `#[shared]`, if there is exactly one.
///
/// The marker travels with the declaration, so renaming the type cannot
/// silently disable shared-aware counting the way a literal spelling can —
/// this module used to compare `show_name_path name` to `"Borrow"`, and a
/// rename that missed that literal would have quietly turned every shared
/// read into an owning use. Fail closed: zero candidates, or more than one,
/// means no shared type; a missed real shared reference costs one advisory
/// `copy_required`.
pub def shared_inductive (s : Scope) : Option Inductive :=
    let sd : ScopeData := scope_globals s in
    shared_inductive_go (name_map_values sd.inductives) Option.none

#[partial]
def shared_inductive_go (inds : List Inductive) (found : Option Inductive) : Option Inductive :=
    match inds {
        List.empty => found,
        List.cons ind rest =>
            match ind {
                // A second `#[shared]` type is ambiguous, not a tie-break:
                // stop and deny.
                Inductive.mk _name _params _typ _ctors attrs _vis =>
                    if has_attr (Identifier.id "shared") attrs then
                        match found {
                            Option.some _ => Option.none,
                            Option.none => shared_inductive_go rest (Option.some ind),
                        }
                    else shared_inductive_go rest found,
            },
    }

/// The set `head_is_shared_of`/`head_is_shared_get` check a spine head's
/// rendered name against — like `ctor_name_set`, but scoped to exactly the
/// `#[shared]` inductive, not every registered constructor. Built once per
/// caller, same as `ctors`.
///
/// Both spellings are DERIVED from that inductive's own rendered name
/// (`<Ind>.of` and `<Ind>.get`), so they are correct whatever the type is
/// called. The bare spelling (`"of"`) is registered ONLY when the shared
/// inductive is the SOLE inductive in scope declaring a constructor by that
/// name — failing closed on exactly the ambiguity `ctor_field_type` above
/// already fails closed on, so a same-named `of` on some other type is not
/// counted as a shared read. The bare `"get"` is never registered: `get` is
/// an ordinary def name (`std/path.mo` declares one).
pub def shared_name_set (s : Scope) : HashMap String Bool :=
    let empty : HashMap String Bool := str_map_empty in
    match shared_inductive s {
        Option.none => empty,
        Option.some ind =>
            match ind {
                Inductive.mk name _params _typ _ctors _attrs _vis =>
                    let base : String := show_name_path name in
                    let dotted : HashMap String Bool :=
                        str_map_insert (String.concat base ".of") true
                            (str_map_insert (String.concat base ".get") true str_map_empty) in
                    shared_bare_of dotted s,
            },
    }

/// Add the bare `"of"` spelling when the sole `of`-declaring inductive is
/// the `#[shared]` one. `Shared.get`'s dotted spelling is derived on the
/// same path by the view rule (Stage 3), from the same `shared_inductive`.
def shared_bare_of (names : HashMap String Bool) (s : Scope) : HashMap String Bool :=
    let of_id : NamePath := NamePath.mk (List.cons (Identifier.id "of") List.empty) in
    match scope_find_all_inductives_by_constructor of_id s {
        List.cons only rest =>
            match rest {
                List.empty =>
                    match only {
                        Inductive.mk _name _params _typ _ctors attrs _vis =>
                            if has_attr (Identifier.id "shared") attrs
                            then str_map_insert "of" true names
                            else names,
                    },
                List.cons _ _ => names,
            },
        List.empty => names,
    }

// ─── Shared-aware use counting ──────────────────────────────────────
//
// The gap this closes: `f (x); g (x)` uses `x`
// twice but consumes it ZERO times, so the raw `count` over-uses the
// binder even though every use is genuinely free. The affine gate
// (`affine.mo`'s `check_binder`) must compare against the uses that
// count against Σ, not the uses that merely mention the name.

/// Uses of `target` in `t` that count against the affine budget:
/// `uses_of` minus the occurrences that are the DIRECT argument of a
/// real `Shared.of` call (per `head_is_shared_of`).
///
/// `borrowed_here` says this subterm IS that direct argument, and only
/// a `Term.var` under it is excused. Anything nested deeper resets:
/// `(f x)` runs `f x` to produce the borrowed value, which is
/// a real use of `x`, so excusing it would hide a genuine double-use.
/// The asymmetry is deliberate in the same direction as everything else
/// here — a missed borrow costs one advisory `copy_required` (fail
/// closed); a wrongly excused use would be a false negative.
///
/// Combination rules are `uses_of`'s EXACTLY — same sums, same
/// per-branch maxes — so `uses_of - borrow_aware_uses` is a
/// branch-consistent borrowed count. That is why `BinderUse.borrowed`
/// is computed as the difference rather than by a separate borrowed
/// walk: two walks that each take their own max across match arms
/// would subtract a borrow in one arm from a use in another, and the
/// gate would let a binder through that one arm genuinely over-uses.
#[partial]
pub def borrow_aware_uses (borrows : HashMap String Bool) (target : I64) (t : Term) : I64 :=
    borrow_aware_at borrows false target t

#[partial]
def borrow_aware_at (borrows : HashMap String Bool) (borrowed_here : Bool) (target : I64) (t : Term) : I64 :=
    match t {
        Term.var idx _dbg =>
            if I64.beq idx target then (if borrowed_here then 0 else 1) else 0,
        Term.var_macro _idx _dbg => 0,
        // A lambda body is a closure the borrow may wrap but does not
        // enter: occurrences inside are captured, which is a real use.
        Term.lam _b _typ body => borrow_aware_at borrows false (target + 1) body,
        // Non-explicit `pi` (the former `forall`) still binds; explicit
        // `pi` is a compile-time function type and contributes nothing.
        Term.pi b _arg ret =>
            if Bool.not (binder_is_explicit b)
            then borrow_aware_at borrows false (target + 1) ret
            else 0,
        Term.app callee arg =>
            let head : Term := app_spine_head callee in
            borrow_aware_at borrows false target callee
                + borrow_aware_at borrows (head_is_shared_of borrows head) target arg,
        Term.lit value => borrow_aware_literal borrows borrowed_here target value,
        Term.ntv n =>
            match n {
                Native.mk _name _num_args args => borrow_aware_opt_args borrows target args,
            },
        Term.con c =>
            match c {
                Con.mk _name _typ_name _num_args args => borrow_aware_opt_args borrows target args,
            },
        Term.sort _level => 0,
        Term.hole => 0,
        Term.quote_ _inner => 0,
        Term.ctx _loc inner => borrow_aware_at borrows borrowed_here target inner,
        // Same treatment as `borrow_aware_opt_args`: no cubical primitive
        // argument position is documented as a borrow site.
        Term.cubical c => match c { { prim := _, args := args } => borrow_aware_terms borrows target args },
        // Same split as `if_`/`match_` above: the scrutinee decides (not
        // borrowed), the minor that fires IS the borrowed value (inherits
        // `borrowed_here`), and exactly one does, so MAX across them.
        Term.elim e =>
            match e {
                { inductive := _, levels := _, params := _, indices := _,
                    motive := _, minors := minors, scrutinee := scrutinee } =>
                        borrow_aware_at borrows false target scrutinee
                            + borrow_aware_minors borrows borrowed_here target (minor_bodies minors),
            },
        // A projection is not a borrow site, and its target is read (the
        // projection observes it), so it counts as an ordinary occurrence.
        Term.proj _ctor _idx inner => borrow_aware_at borrows false target inner,
    }

/// Max over minors, mirroring `borrow_aware_cases`: exactly one fires.
#[partial]
def borrow_aware_minors (borrows : HashMap String Bool) (borrowed_here : Bool) (target : I64) (ts : List Term) : I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest =>
            i64_max (borrow_aware_at borrows borrowed_here target t)
                (borrow_aware_minors borrows borrowed_here target rest),
    }

/// Plain-`List Term` SUM for `Term.cubical`'s `args` -- `borrow_aware_opt_args`
/// is for `Con`/`Native`'s `List (Option Term)` instead.
#[partial]
def borrow_aware_terms (borrows : HashMap String Bool) (target : I64) (ts : List Term) : I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest => borrow_aware_at borrows false target t + borrow_aware_terms borrows target rest,
    }

#[partial]
def borrow_aware_literal (borrows : HashMap String Bool) (borrowed_here : Bool) (target : I64) (l : Literal) : I64 :=
    match l {
        Literal.str _v => 0,
        Literal.char _v => 0,
        Literal.num _n _suf => 0,
        Literal.flt _t _suf => 0,
        // The condition runs to DECIDE, so it is a real use; the branch
        // that runs IS the value being borrowed, so it inherits the
        // flag — `(if c then x else y)` really does borrow
        // `x`.
        Literal.if_ cond then_ else_ =>
            borrow_aware_at borrows false target cond
                + i64_max (borrow_aware_at borrows borrowed_here target then_)
                    (borrow_aware_at borrows borrowed_here target else_),
        // Same split as `if_`: scrutinee to decide, arm body is the
        // borrowed value.
        Literal.match_ scrut cases =>
            borrow_aware_at borrows false target scrut
                + borrow_aware_cases borrows borrowed_here target cases,
        // Field values are stored into a new value first; the borrow
        // wraps the result, not the fields.
        Literal.struct_lit fields _type_name => borrow_aware_fields borrows target fields,
        Literal.struct_update base fields =>
            borrow_aware_at borrows false target base + borrow_aware_fields borrows target fields,
    }

#[partial]
def borrow_aware_cases (borrows : HashMap String Bool) (borrowed_here : Bool) (target : I64) (cases : List MatchCase) : I64 :=
    match cases {
        List.empty => 0,
        List.cons c rest =>
            i64_max (borrow_aware_case borrows borrowed_here target c)
                (borrow_aware_cases borrows borrowed_here target rest),
    }

#[partial]
def borrow_aware_case (borrows : HashMap String Bool) (borrowed_here : Bool) (target : I64) (c : MatchCase) : I64 :=
    match c {
        MatchCase.mk _name args body _fp _typ_name =>
            borrow_aware_at borrows borrowed_here (target + List.length args) body,
    }

#[partial]
def borrow_aware_fields (borrows : HashMap String Bool) (target : I64) (fields : List StructLitField) : I64 :=
    match fields {
        List.empty => 0,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value =>
                    borrow_aware_at borrows false target value + borrow_aware_fields borrows target rest,
            },
    }

#[partial]
def borrow_aware_opt_args (borrows : HashMap String Bool) (target : I64) (args : List (Option Term)) : I64 :=
    match args {
        List.empty => 0,
        List.cons a rest =>
            match a {
                Option.some t => borrow_aware_at borrows false target t + borrow_aware_opt_args borrows target rest,
                Option.none => borrow_aware_opt_args borrows target rest,
            },
    }

/// `ctx` is the position the CURRENT subterm occupies. A `Term.var`
/// matching `target` contributes 1 when that position is an owning one.
#[partial]
def owning_at_mode (ctors : HashMap String Bool) (borrows : HashMap String Bool) (fn_mode : Bool) (ctx : UsePos) (target : I64) (t : Term) : I64 :=
    match t {
        Term.var idx _dbg =>
            if I64.beq idx target then (if pos_is_owning fn_mode ctx then 1 else 0) else 0,
        Term.var_macro _idx _dbg => 0,
        // A binder resets the position: its body is the value the
        // closure produces, not whatever slot the closure itself fills.
        Term.lam _b _typ body => owning_at_mode ctors borrows fn_mode UsePos.up_value (target + 1) body,
        // Non-explicit `pi` (the former `forall`) still binds; explicit
        // `pi` is a compile-time function type and contributes nothing.
        Term.pi b _arg ret =>
            if Bool.not (binder_is_explicit b)
            then owning_at_mode ctors borrows fn_mode UsePos.up_value (target + 1) ret
            else 0,
        Term.app callee arg =>
            let head : Term := app_spine_head callee in
            let arg_pos : UsePos :=
                // Borrowing wins over "is a constructor at all": `of`
                // IS registered in `ctors` (it is a real constructor),
                // so this check must come first or `head_is_ctor` would
                // shadow it and every borrow would count as an owning
                // store -- the exact miscount B1 exists to prevent.
                if head_is_shared_of borrows head then UsePos.up_shared_arg
                else if head_is_ctor ctors head || head_is_list_literal_cons head then UsePos.up_con_field
                else UsePos.up_app_arg in
            owning_at_mode ctors borrows fn_mode UsePos.up_app_head target callee + owning_at_mode ctors borrows fn_mode arg_pos target arg,
        Term.lit value => owning_at_literal ctors borrows fn_mode ctx target value,
        // A native's arguments are call arguments, not stores.
        Term.ntv n =>
            match n {
                Native.mk _name _num_args args => owning_at_opt_args ctors borrows fn_mode UsePos.up_app_arg target args,
            },
        Term.con c =>
            match c {
                Con.mk _name _typ_name _num_args args => owning_at_opt_args ctors borrows fn_mode UsePos.up_con_field target args,
            },
        Term.sort _level => 0,
        Term.hole => 0,
        Term.quote_ _inner => 0,
        Term.ctx _loc inner => owning_at_mode ctors borrows fn_mode ctx target inner,
        // A cubical primitive's arguments are call arguments, not
        // stores -- same treatment as `Term.ntv` just above.
        Term.cubical c =>
            match c { { prim := _, args := args } => owning_at_terms ctors borrows fn_mode UsePos.up_app_arg target args },
        // Mirrors `owning_at_literal`'s `match_` arm: the scrutinee is
        // inspected, not owned; the minor that fires inherits `ctx`
        // (whatever position the whole `elim` occupies), and exactly one
        // does, so MAX across them.
        Term.elim e =>
            match e {
                { inductive := _, levels := _, params := _, indices := _,
                    motive := _, minors := minors, scrutinee := scrutinee } =>
                        owning_at_mode ctors borrows fn_mode UsePos.up_scrutinee target scrutinee
                            + owning_at_minors ctors borrows fn_mode ctx target (minor_bodies minors),
            },
        // A projection READS its target (it selects a field), so the target
        // is a read, never a store -- `up_app_arg` is the read-shaped
        // position. The result inherits this node's own `ctx`, because the
        // projected field is what the enclosing expression sees.
        Term.proj _ctor _idx inner => owning_at_mode ctors borrows fn_mode UsePos.up_app_arg target inner,
    }

/// Max over minors, mirroring `owning_at_cases`: exactly one fires.
#[partial]
def owning_at_minors
    (ctors : HashMap String Bool)
    (borrows : HashMap String Bool)
    (fn_mode : Bool)
    (ctx : UsePos)
    (target : I64)
    (ts : List Term) :
    I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest =>
            i64_max (owning_at_mode ctors borrows fn_mode ctx target t) (owning_at_minors ctors borrows fn_mode ctx target rest),
    }

/// Plain-`List Term` SUM for `Term.cubical`'s `args` -- `owning_at_opt_args`
/// is for `Con`/`Native`'s `List (Option Term)` instead.
#[partial]
def owning_at_terms
    (ctors : HashMap String Bool)
    (borrows : HashMap String Bool)
    (fn_mode : Bool)
    (ctx : UsePos)
    (target : I64)
    (ts : List Term) :
    I64 :=
    match ts {
        List.empty => 0,
        List.cons t rest => owning_at_mode ctors borrows fn_mode ctx target t + owning_at_terms ctors borrows fn_mode ctx target rest,
    }

def pos_is_owning (fn_mode : Bool) (p : UsePos) : Bool :=
    match p {
        UsePos.up_con_field => true,
        UsePos.up_value => true,
        UsePos.up_shared_arg => false,
        UsePos.up_app_head => false,
        UsePos.up_scrutinee => false,
        // The one position whose meaning depends on the binder's type: a
        // call argument is a read for a data value (the callee may borrow
        // it) and a MOVE for a closure (the callee owns its env).
        UsePos.up_app_arg => fn_mode,
    }

#[partial]
def owning_at_literal (ctors : HashMap String Bool) (borrows : HashMap String Bool) (fn_mode : Bool) (ctx : UsePos) (target : I64) (l : Literal) : I64 :=
    match l {
        Literal.str _v => 0,
        Literal.char _v => 0,
        Literal.num _n _suf => 0,
        Literal.flt _t _suf => 0,
        // Branches inherit the position the whole `if` occupies, and
        // combine by MAX for the same reason `uses_of` does -- only one
        // of them runs, so only one of them owns.
        Literal.if_ cond then_ else_ =>
            owning_at_mode ctors borrows fn_mode UsePos.up_scrutinee target cond
                + i64_max (owning_at_mode ctors borrows fn_mode ctx target then_) (owning_at_mode ctors borrows fn_mode ctx target else_),
        Literal.match_ scrut cases =>
            owning_at_mode ctors borrows fn_mode UsePos.up_scrutinee target scrut + owning_at_cases ctors borrows fn_mode ctx target cases,
        Literal.struct_lit fields _type_name => owning_at_fields ctors borrows fn_mode target fields,
        // The base of a struct update is consumed to build the new one.
        Literal.struct_update base fields =>
            owning_at_mode ctors borrows fn_mode UsePos.up_con_field target base + owning_at_fields ctors borrows fn_mode target fields,
    }

#[partial]
def owning_at_cases (ctors : HashMap String Bool) (borrows : HashMap String Bool) (fn_mode : Bool) (ctx : UsePos) (target : I64) (cases : List MatchCase) : I64 :=
    match cases {
        List.empty => 0,
        List.cons c rest =>
            i64_max (owning_at_case ctors borrows fn_mode ctx target c) (owning_at_cases ctors borrows fn_mode ctx target rest),
    }

#[partial]
def owning_at_case (ctors : HashMap String Bool) (borrows : HashMap String Bool) (fn_mode : Bool) (ctx : UsePos) (target : I64) (c : MatchCase) : I64 :=
    match c {
        MatchCase.mk _name args body _fp _typ_name => owning_at_mode ctors borrows fn_mode ctx (target + List.length args) body,
    }

#[partial]
def owning_at_fields (ctors : HashMap String Bool) (borrows : HashMap String Bool) (fn_mode : Bool) (target : I64) (fields : List StructLitField) : I64 :=
    match fields {
        List.empty => 0,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value =>
                    owning_at_mode ctors borrows fn_mode UsePos.up_con_field target value + owning_at_fields ctors borrows fn_mode target rest,
            },
    }

#[partial]
def owning_at_opt_args (ctors : HashMap String Bool) (borrows : HashMap String Bool) (fn_mode : Bool) (ctx : UsePos) (target : I64) (args : List (Option Term)) : I64 :=
    match args {
        List.empty => 0,
        List.cons a rest =>
            match a {
                Option.some t => owning_at_mode ctors borrows fn_mode ctx target t + owning_at_opt_args ctors borrows fn_mode ctx target rest,
                Option.none => owning_at_opt_args ctors borrows fn_mode ctx target rest,
            },
    }

// ─── Per-binder collection ─────────────────────────────────────────

/// Where a binder came from. Enough to read a report by; deliberately
/// NOT enough to reconstruct the binding site, which the report does not
/// need and which `Term` cannot supply anyway.
///
/// `bk_let` is a `let` / beta-redex (`app (lam x body) value`), which the
/// parser produces for both `let x := e in ...` and `let x <- e; ...`'s
/// continuation. It is distinguished from `bk_lam` because the two
/// attribute differently: a do-bind binder takes the callee's `IO`
/// payload, while a plain `let` binder takes the value itself.
pub type BinderKind {
    bk_lam,
    bk_let,
    bk_match,
}

/// One binder and how many times its body uses it.
///
/// `typ` is `Term.hole` when unknown. That is the honest state for a
/// match-arm binder here: its type comes from the matched constructor's
/// `InductConstructor.params`, which needs the scrutinee's inductive
/// resolved, which needs a `Scope` this module deliberately does not
/// take (it stays a pure function of the term). The report's driver
/// fills those in where it can.
pub struct BinderUse {
    name : Identifier,
    kind : BinderKind,
    typ : Term,
    count : I64,
    /// For a `bk_match` binder, the constructor whose pattern bound it;
    /// `Identifier.id ""` for a `bk_lam` one. Paired with `pos`, this is
    /// everything `attribute_binder_types` needs to look the real type
    /// up later, without this walk taking a `Scope`.
    ctor : Identifier := Identifier.id "",
    /// Owning uses of this binder — `owning_uses` on its body. `0` or
    /// `1` means it is borrowable as written (one move, the rest
    /// reads); `2` or more means it genuinely needs duplication.
    owning : I64 := 0,
    /// Borrowed uses — `count` minus `borrow_aware_uses` on this
    /// binder's body: the occurrences that are the direct argument of a
    /// real `Shared.of` call. Computed as a difference because the two
    /// walks share branch-combination rules, which keeps it exact where
    /// one match arm borrows what another arm consumes; a separately
    /// borrowed-per-branch-maxed count would under-count there. The
    /// affine gate in `affine.mo` compares `count - borrowed`, not
    /// `count`.
    borrowed : I64 := 0,
    /// Position of this binder within that constructor's arguments, in
    /// written order, 0-based. `-1` for a `bk_lam` binder.
    ///
    /// NOT the de-Bruijn index -- pattern binders are pushed left to
    /// right, so the binder at written position `i` of `n` sits at index
    /// `n - 1 - i` inside the body. `collect_case_args` computes both.
    pos : I64 := 0 - 1,
    /// Moves of a FUNCTION-typed binder — `function_moves` on its body.
    /// `0` or `1` is affine-legal; a second move is a second transfer of
    /// the closure. Zero for every non-function binder, which uses
    /// `owning` instead.
    moves : I64 := 0,
    /// This binder holds a **borrowed view** of a `Shared` payload: it was
    /// bound from `_` (or aliased from one, or bound by matching
    /// on one). A view may be read, matched, called and passed to another
    /// `Shared` parameter, but it is not an owner — storing it, returning
    /// it, or passing it to an owning parameter is `borrowed_value_escapes`
    /// (`affine.mo`), and it never gets a drop point (`dropck.mo`).
    ///
    /// Deliberately NOT defaulted. A field default whose value is a
    /// CONSTRUCTOR (`false`) breaks the Rust host's lowering
    /// (`lower: UnresolvedAtom`): the default is spliced into every
    /// literal that omits the field, and a constructor's atom is not in
    /// the spliced def's `atom_paths`. Defaults that name a DEF (like
    /// `ctor`'s `Identifier.id ""`) are fine. Every literal supplies it.
    view : Bool,
    /// The binder's `declared` multiplicity (`Param.mult`). Always
    /// `Multiplicity.many` since the `!`/`?`/`%` prefix syntax was
    /// removed from the grammar — the field stays because the runtime
    /// matches `Param` positionally. `collect_binder_uses_with_params`
    /// fills a def's leading binders from `Def.params`; a match binder takes
    /// the constructor field's `Param.mult`. The affine judgement
    /// (`affine.mo`'s `check_binders_go`) reads this instead of hardcoding
    /// `many`.
    ///
    /// No default, for the same constructor-valued-default reason as
    /// `view` above. Every literal supplies it.
    declared : Multiplicity,
    /// For a binder whose written annotation is a hole, the INITIALIZER it
    /// was bound from, when the collector can see one (`let x <- m` /
    /// `app (app bind m) (lam x => ...)`). `attribute_one` uses it to
    /// recover the binder's type through the callee's declared return type,
    /// so a `Cell` bound by a do-block is not left unattributable -- the
    /// fail-open exemption would otherwise make every `let c <- Cell.new`
    /// unenforced. `Option.none` everywhere else.
    init : Option Term,
    /// Uses of this binder UNDER a nested `lam` -- a closure capture.
    /// A closure body counts its captures once but may run many times
    /// (and, with eager fibers, on another thread), so a linear or proof
    /// value may not be captured. `0` is an ordinary literal default and
    /// is safe to omit.
    captured : I64 := 0,
}

/// Typed accessors, one per field this module's own tests read.
///
/// NOT redundant with the struct's field syntax: a `#[test] def` whose
/// body is a bare struct field access takes the FIELD's LLVM type as its
/// own return type in the self-hosted backend (`i1`/`i64` mismatch at
/// `llc`, or an undefined `@P.mk`), and only the compiled runner shows
/// it. Reading through an ordinary def is the documented workaround, and
/// `Def.name` (`lang/types.mo:1021`) is the existing precedent for the
/// name-shadows-field spelling.
pub def BinderUse.count (u : BinderUse) : I64 := u.count

pub def BinderUse.name (u : BinderUse) : Identifier := u.name

pub def BinderUse.typ (u : BinderUse) : Term := u.typ

pub def BinderUse.kind (u : BinderUse) : BinderKind := u.kind

pub def BinderUse.ctor (u : BinderUse) : Identifier := u.ctor

pub def BinderUse.pos (u : BinderUse) : I64 := u.pos

pub def BinderUse.owning (u : BinderUse) : I64 := u.owning

pub def BinderUse.borrowed (u : BinderUse) : I64 := u.borrowed

pub def BinderUse.view (u : BinderUse) : Bool := u.view

pub def BinderUse.moves (u : BinderUse) : I64 := u.moves

pub def BinderUse.declared (u : BinderUse) : Multiplicity := u.declared

pub def BinderUse.captured (u : BinderUse) : I64 := u.captured

pub def BinderUse.init (u : BinderUse) : Option Term := u.init

// ─── View provenance ────────────────────────────────────────────────
//
// A `Shared.get` result is a borrowed view of the payload. The checker has
// to know WHICH binder holds one, including through a `let` alias, a match
// on a view, and a re-wrap by `Shared.of` (which names the same payload
// again rather than an owner). That is a de-Bruijn-indexed flag per binder
// scope, carried alongside the term as it is walked.
//
// `inherit` is the fail-closed flag for `Term.elim` minors: their binders
// arrive as lambdas under a scrutinee this walk does not descend into, so a
// view scrutinee marks every binder beneath it. Over-marking reports a
// needless escape; under-marking would let a view be stored.

pub struct ViewEnv {
    /// One flag per binder scope, innermost first (`flags[0]` is the
    /// innermost binder).
    flags : List Bool := List.empty,
    inherit : Bool := false,
}

def view_push (v : Bool) (e : ViewEnv) : ViewEnv :=
    let out : ViewEnv := { flags := List.cons v e.flags, inherit := e.inherit } in
    out

def view_lookup (idx : I64) (e : ViewEnv) : Bool :=
    if I64.lt idx 0 then false else view_lookup_go idx e.flags

#[terminating flags]
def view_lookup_go (idx : I64) (flags : List Bool) : Bool :=
    match flags {
        List.empty => false,
        List.cons v rest => if I64.beq idx 0 then v else view_lookup_go (idx - 1) rest,
    }

/// The bit to record for a binder whose own definition computed `v`.
def view_binder (v : Bool) (e : ViewEnv) : Bool :=
    if e.inherit then true else v

/// The innermost binder at de-Bruijn `idx` is a view?
def view_at (idx : I64) (e : ViewEnv) : Bool :=
    if e.inherit then true else view_lookup idx e

/// Is `t` a term that yields a borrowed view?
///
/// True for a `Shared.get` application, a `Shared.of` whose argument is
/// itself a view (a re-wrap names the same payload), a variable whose
/// binder is a view, and a shape that COMBINES one: the result of an
/// `if`/`match` arm or a constructed value. Anywhere else — notably an
/// ordinary function call, which produces a fresh value — the answer is
/// false. The residual hole is a def that returns a field of its argument
/// without saying so (the plan's R8 family).
/// `#[terminating]`: the `Term.elim` arm descends through
/// `expr_is_view_minors` (a `#[partial]` list walk) back into this function
/// with a minor's peeled body, which the positional decrease check cannot see
/// as a structural subterm of `t` -- the same weak-check case the attribute
/// documents. The walk is well-founded: each recursion strips a constructor
/// node or a list cell.
#[terminating]
pub def expr_is_view (shareds : HashMap String Bool) (e : ViewEnv) (t : Term) : Bool :=
    match t {
        Term.var idx _dbg => view_at idx e,
        Term.var_macro _idx _dbg => false,
        Term.ctx _loc inner => expr_is_view shareds e inner,
        // A closure VALUE is not a view. A view captured into one is not
        // tracked (the plan's closure-capture gap); treating the closure
        // itself as a view rejected storing it, which is unrelated.
        Term.lam _b _typ body => false,
        Term.pi b arg ret =>
            if binder_is_explicit b
            then expr_is_view shareds e arg
            else expr_is_view shareds (view_push false e) ret,
        // A VALUE-PRESERVING application only: `Shared.get` yields the
        // payload view, and `<view>` names it again. An ordinary
        // call produces a fresh value (e.g. `List.map` rebuilds the list),
        // so it is NOT a view -- treating it as one rejected storing or
        // returning legitimate results. A projection helper that does
        // return an alias is a known gap (the plan's R8 family).
        Term.app callee arg =>
            if head_is_shared_get shareds (app_spine_head callee) then true
            else if head_is_shared_of shareds (app_spine_head callee)
                then expr_is_view shareds e arg
                else false,
        Term.lit value => expr_is_view_literal shareds e value,
        Term.ntv n => match n { Native.mk _name _num args => expr_is_view_opt_args shareds e args },
        Term.con c => match c { Con.mk _name _typ _num args => expr_is_view_opt_args shareds e args },
        Term.sort _level => false,
        Term.hole => false,
        Term.quote_ _inner => false,
        Term.cubical c =>
            match c { { prim := _, args := args } => expr_is_view_terms shareds e args },
        // Mirrors the `Literal.match_` arm above: the result is a view when
        // the scrutinee is, or when some minor's body is with its field
        // binders marked as views. Minors are lambda chains, so peel the
        // leading binders and push the scrutinee's flag for each. Peeling
        // ALL leading lambdas over-marks a minor whose body is itself a
        // closure -- the documented safe direction (a needless escape
        // report, never a stored view). Destructured, not projected: the
        // termination checker needs the pattern-bound form.
        Term.elim elim =>
            match elim {
                { inductive := _, levels := _, params := _, indices := _, motive := _,
                    minors := minors, scrutinee := scrutinee } =>
                        let sv : Bool := expr_is_view shareds e scrutinee in
                        sv || expr_is_view_minors shareds e sv (minor_bodies minors),
            },
        // A projection of a VIEW is a view: `proj i (v : View A)` has type
        // `View F`, so a binder bound from it may be read but never owning.
        // This is the provenance half of the (view) rule
        // (`plans/type-system/view-projection.md` §4); the typing half lives
        // in `infer.mo`.
        Term.proj _ctor _idx target => expr_is_view shareds e target,
    }

/// OR over a dependent match's positional minors -- see the `Term.elim`
/// arm in `expr_is_view`.
#[partial]
def expr_is_view_minors (shareds : HashMap String Bool) (e : ViewEnv) (scrut_view : Bool) (minors : List Term) : Bool :=
    match minors {
        List.empty => false,
        List.cons m rest =>
            expr_is_view_minor shareds e scrut_view m
                || expr_is_view_minors shareds e scrut_view rest,
    }

/// Peel a minor's leading `Term.lam` binders (transparent `ctx` included),
/// pushing one view flag per binder, then ask whether the body is a view.
#[partial]
def expr_is_view_minor (shareds : HashMap String Bool) (e : ViewEnv) (scrut_view : Bool) (minor : Term) : Bool :=
    let peeled : Term := term_peel minor in
    match peeled {
        Term.lam _b _typ body => expr_is_view_minor shareds (view_push scrut_view e) scrut_view body,
        _ => expr_is_view shareds e peeled,
    }

#[partial]
def expr_is_view_terms (shareds : HashMap String Bool) (e : ViewEnv) (ts : List Term) : Bool :=
    match ts {
        List.empty => false,
        List.cons t rest => expr_is_view shareds e t || expr_is_view_terms shareds e rest,
    }

#[partial]
def expr_is_view_opt_args (shareds : HashMap String Bool) (e : ViewEnv) (args : List (Option Term)) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            match a {
                Option.some t => expr_is_view shareds e t || expr_is_view_opt_args shareds e rest,
                Option.none => expr_is_view_opt_args shareds e rest,
            },
    }

#[partial]
def expr_is_view_literal (shareds : HashMap String Bool) (e : ViewEnv) (l : Literal) : Bool :=
    match l {
        Literal.str _v => false,
        Literal.char _v => false,
        Literal.num _n _suf => false,
        Literal.flt _t _suf => false,
        Literal.if_ cond then_ else_ =>
            expr_is_view shareds e cond || expr_is_view shareds e then_ || expr_is_view shareds e else_,
        // A match's pattern binders are views exactly when its scrutinee
        // is — matching a view yields views of the fields.
        Literal.match_ scrut cases =>
            let sv : Bool := expr_is_view shareds e scrut in
            sv || expr_is_view_cases shareds e sv cases,
        Literal.struct_lit fields _type_name => expr_is_view_fields shareds e fields,
        Literal.struct_update base fields =>
            expr_is_view shareds e base || expr_is_view_fields shareds e fields,
    }

#[partial]
def expr_is_view_cases (shareds : HashMap String Bool) (e : ViewEnv) (scrut_view : Bool) (cases : List MatchCase) : Bool :=
    match cases {
        List.empty => false,
        List.cons c rest =>
            match c {
                MatchCase.mk _name args body _fp _typ_name =>
                    expr_is_view shareds (view_push_args args scrut_view e) body
                        || expr_is_view_cases shareds e scrut_view rest,
            },
    }

#[partial]
def expr_is_view_fields (shareds : HashMap String Bool) (e : ViewEnv) (fields : List StructLitField) : Bool :=
    match fields {
        List.empty => false,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value =>
                    expr_is_view shareds e value || expr_is_view_fields shareds e rest,
            },
    }

/// Push one flag per pattern binder of a match case.
#[partial]
def view_push_args (args : List Identifier) (v : Bool) (e : ViewEnv) : ViewEnv :=
    match args {
        List.empty => e,
        List.cons _ rest => view_push_args rest v (view_push v e),
    }

// ─── Inline views at owning positions (S1) ──────────────────────────
//
// A view bound to a NAME is `affine.mo`'s `BinderUse.view` rule. An
// inline `Shared.get` has no binder, so `Pair.pair (// (t)) t` stores a view beside its owner and nothing reports
// it (P36 of `plans/type-system/shared-soundness.md`). This walk applies
// the same escape judgement to an INLINE view that reaches an owning
// position: a constructor field, a list-literal element, a struct
// field, or the value a scope produces.
//
// The positions are `owning_at_mode`'s, verbatim -- the same `UsePos`
// classification the affine budget uses, so the two cannot drift apart.
// What this walk adds is the view's PAYLOAD TYPE: a `Copy` payload makes
// the escape sound (copying it out is the copy), and that judgement
// belongs to `affine.mo`, which owns Copy resolution. So the walk reports
// the payload type it can NAME and leaves `Term.hole` where it cannot --
// `affine.mo` then leaves a hole alone under enforcement and reports it in
// the strict report (`inline_escape_errors` says why: a `let h :=
// x` binder arrives with a hole, so failing closed there would
// reject most of `std` for a reason unrelated to escaping).

/// One inline borrowed view found in an owning position.
pub struct InlineViewEscape {
    /// What a diagnostic reports: the variable the view borrows from
    /// when the expression names one (`(x)` reports
    /// `x`), otherwise the borrowed operation itself (`Shared.get`).
    name : Identifier,
    /// The payload type, when the walk can name it; `Term.hole` when it
    /// cannot.
    payload : Term,
}

pub def InlineViewEscape.name (v : InlineViewEscape) : Identifier := v.name

pub def InlineViewEscape.payload (v : InlineViewEscape) : Term := v.payload

/// Every inline borrowed view `t` hands to an owning position, in source
/// order.
///
/// The walk starts in `up_value` -- a def body's result -- and resets to
/// it at every binder, matching `owning_at_mode`: a closure's body is the
/// value the closure produces, so a closure returning a view is caught
/// too (`List.map (fn x => h) xs` stores views).
pub def inline_view_escapes (ctors : HashMap String Bool) (shareds : HashMap String Bool) (t : Term) : List InlineViewEscape :=
    List.reverse (escape_at ctors shareds List.empty UsePos.up_value t List.empty)

/// The annotation of the binder at de-Bruijn `idx`, innermost first. The
/// environment is a list of binder annotations in scope order; a binder
/// this walk cannot type (a match field) is pushed as a hole.
#[partial]
def type_env_at (env : List Term) (idx : I64) : Term :=
    match env {
        List.empty => Term.hole,
        List.cons typ rest => if I64.beq idx 0 then typ else type_env_at rest (idx - 1),
    }

/// The `A` in a `Shared A`, or a hole when `t` is not that application.
///
/// The head spelling is checked through the SAME derived name
/// `shared_name_set` registers (`<Ind>.of`), so a renamed shared type keeps
/// working and no literal `"Shared"` is compared.
def shared_payload_type (shareds : HashMap String Bool) (t : Term) : Term :=
    match term_peel t {
        Term.app f arg =>
            match spine_head_name f {
                Option.some n =>
                    if name_is_shared shareds (String.concat n ".of") then arg else Term.hole,
                Option.none => Term.hole,
            },
        _ => Term.hole,
    }

/// The type of a simple expression -- a variable, whose annotation the
/// environment carries. Anything computed is a hole: naming its type is
/// inference, not this walk.
def simple_expr_type (env : List Term) (t : Term) : Term :=
    match term_peel t {
        Term.var idx _dbg => type_env_at env idx,
        _ => Term.hole,
    }

/// The payload type of the value `arg` lends: the `A` in its `Shared A`,
/// or -- for the re-wrap `x` -- `x`'s own type.
def borrowed_payload_type (shareds : HashMap String Bool) (env : List Term) (arg : Term) : Term :=
    match term_peel arg {
        Term.app callee inner =>
            if head_is_shared_of shareds (app_spine_head callee)
            then simple_expr_type env inner
            else Term.hole,
        _ => shared_payload_type shareds (simple_expr_type env arg),
    }

/// The name a diagnostic reports for an inline view: the variable it
/// borrows from when the shape names one, else the borrowed operation.
#[partial]
def borrowed_owner_name (shareds : HashMap String Bool) (arg : Term) : Identifier :=
    match term_peel arg {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => id,
                DebugName.unnamed => Identifier.id "Shared.get",
            },
        Term.app callee inner =>
            if head_is_shared_of shareds (app_spine_head callee)
            then borrowed_owner_name shareds inner
            else Identifier.id "Shared.get",
        _ => Identifier.id "Shared.get",
    }

/// The escape `t` IS, when its root is an inline borrowed view.
///
/// A bare VARIABLE is deliberately not one: a view bound to a name is the
/// binder rule's job, and reporting it here as well would turn every
/// bound-view diagnostic into two. `<view>` is a view of the
/// same payload (`expr_is_view`'s rule), so a re-wrap that reaches an
/// owning position escapes as its inner view does.
#[partial]
def inline_view_escape (shareds : HashMap String Bool) (env : List Term) (t : Term) : Option InlineViewEscape :=
    match term_peel t {
        Term.app callee arg =>
            let head : Term := app_spine_head callee in
            if head_is_shared_get shareds head then
                let v : InlineViewEscape :=
                    { name := borrowed_owner_name shareds arg,
                        payload := borrowed_payload_type shareds env arg } in
                Option.some v
            else if head_is_shared_of shareds head then inline_view_escape shareds env arg
            else Option.none,
        _ => Option.none,
    }

/// Peel a `ctx` wrapper BEFORE classifying the term. `inline_view_escape`
/// peels one internally, so flagging the wrapper and then walking its inner
/// term reports the same escape twice -- and elaboration wraps nearly every
/// node, which doubled every diagnostic until this was split out.
#[partial]
def escape_at
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (t : Term)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match t {
        Term.ctx _loc inner => escape_at ctors shareds env ctx inner acc,
        _ => escape_go ctors shareds env ctx t acc,
    }

#[partial]
def escape_go
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (t : Term)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    // `fn_mode` false: an ordinary call argument is a read, and the one
    // position whose meaning depends on the binder's type is out of S1's
    // scope (that is S2's callee-directed judgement).
    let acc2 : List InlineViewEscape :=
        if pos_is_owning false ctx then
            match inline_view_escape shareds env t {
                Option.some v => List.cons v acc,
                Option.none => acc,
            }
        else acc in
    match t {
        Term.var _idx _dbg => acc2,
        Term.var_macro _idx _dbg => acc2,
        // A binder resets the position: its body is the value the closure
        // produces, not the slot the closure itself fills.
        Term.lam _b typ body => escape_at ctors shareds (List.cons typ env) UsePos.up_value body acc2,
        // A non-explicit `pi` binds a TYPE variable: push a hole to keep
        // the de-Bruijn indices aligned, then walk its body. An explicit
        // `pi` is entirely a type position (rule 2 of this file).
        Term.pi b _arg ret =>
            if Bool.not (binder_is_explicit b)
            then escape_at ctors shareds (List.cons Term.hole env) UsePos.up_value ret acc2
            else acc2,
        Term.app callee arg =>
            let head : Term := app_spine_head callee in
            let arg_pos : UsePos :=
                // Same precedence as `owning_at_mode`: a `Shared.of`
                // argument is a borrow before it is a constructor store,
                // because `of` IS a registered constructor.
                if head_is_shared_of shareds head then UsePos.up_shared_arg
                else if head_is_ctor ctors head || head_is_list_literal_cons head then UsePos.up_con_field
                else UsePos.up_app_arg in
            escape_at ctors shareds env UsePos.up_app_head callee
                (escape_at ctors shareds env arg_pos arg acc2),
        Term.lit value => escape_literal ctors shareds env ctx value acc2,
        Term.ntv n =>
            match n {
                Native.mk _name _num_args args => escape_opt_args ctors shareds env UsePos.up_app_arg args acc2,
            },
        Term.con c =>
            match c {
                Con.mk _name _typ_name _num_args args => escape_opt_args ctors shareds env UsePos.up_con_field args acc2,
            },
        Term.sort _level => acc2,
        Term.hole => acc2,
        Term.quote_ _inner => acc2,
        // `escape_at` peels `ctx` before calling this, so this arm is only
        // reachable through a caller that built the wrapper itself; pass the
        // unclassified accumulator so the inner term is counted once.
        Term.ctx _loc inner => escape_at ctors shareds env ctx inner acc,
        Term.cubical c =>
            match c { { prim := _, args := args } => escape_terms ctors shareds env UsePos.up_app_arg args acc2 },
        // The scrutinee decides which minor runs (a read); the minor that
        // does inherits whatever position the whole `elim` occupies.
        Term.elim e =>
            match e {
                { inductive := _, levels := _, params := _, indices := _,
                    motive := _, minors := minors, scrutinee := scrutinee } =>
                        escape_terms ctors shareds env ctx (minor_bodies minors)
                            (escape_at ctors shareds env UsePos.up_scrutinee scrutinee acc2),
            },
        // A projection reads its target, so the target is an argument-shaped
        // read and the RESULT carries this node's own position onward.
        Term.proj _ctor _idx target => escape_at ctors shareds env UsePos.up_app_arg target acc2,
    }

#[partial]
def escape_literal
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (l : Literal)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match l {
        Literal.str _v => acc,
        Literal.char _v => acc,
        Literal.num _n _suf => acc,
        Literal.flt _t _suf => acc,
        // Branches inherit the position the whole `if` occupies: whichever
        // one runs is the value that slot receives.
        Literal.if_ cond then_ else_ =>
            escape_at ctors shareds env ctx else_
                (escape_at ctors shareds env ctx then_
                    (escape_at ctors shareds env UsePos.up_scrutinee cond acc)),
        Literal.match_ scrut cases =>
            escape_cases ctors shareds env ctx cases
                (escape_at ctors shareds env UsePos.up_scrutinee scrut acc),
        Literal.struct_lit fields _type_name => escape_fields ctors shareds env fields acc,
        // The base of a struct update is consumed to build the new one.
        Literal.struct_update base fields =>
            escape_fields ctors shareds env fields
                (escape_at ctors shareds env UsePos.up_con_field base acc),
    }

#[partial]
def escape_cases
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (cases : List MatchCase)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match cases {
        List.empty => acc,
        List.cons c rest => escape_cases ctors shareds env ctx rest (escape_case ctors shareds env ctx c acc),
    }

#[partial]
def escape_case
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (c : MatchCase)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match c {
        MatchCase.mk _name args body _fp _typ_name =>
            escape_at ctors shareds (push_hole_binders (List.length args) env) ctx body acc,
    }

#[partial]
def push_hole_binders (n : I64) (env : List Term) : List Term :=
    if I64.lt n 1 then env else push_hole_binders (n - 1) (List.cons Term.hole env)

#[partial]
def escape_fields
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (fields : List StructLitField)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match fields {
        List.empty => acc,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value =>
                    escape_fields ctors shareds env rest
                        (escape_at ctors shareds env UsePos.up_con_field value acc),
            },
    }

#[partial]
def escape_terms
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (ts : List Term)
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match ts {
        List.empty => acc,
        List.cons t rest => escape_terms ctors shareds env ctx rest (escape_at ctors shareds env ctx t acc),
    }

#[partial]
def escape_opt_args
    (ctors : HashMap String Bool)
    (shareds : HashMap String Bool)
    (env : List Term)
    (ctx : UsePos)
    (args : List (Option Term))
    (acc : List InlineViewEscape) :
    List InlineViewEscape :=
    match args {
        List.empty => acc,
        List.cons a rest =>
            match a {
                Option.some t => escape_opt_args ctors shareds env ctx rest (escape_at ctors shareds env ctx t acc),
                Option.none => escape_opt_args ctors shareds env ctx rest acc,
            },
    }

/// `Binder` -> a printable identifier. An unnamed binder reports as
/// `_`, matching how the corpus already spells a binder nobody reads.
def binder_ident (b : Binder) : Identifier :=
    match binder_name b {
        DebugName.named id => id,
        DebugName.unnamed => Identifier.id "_",
    }

/// Every binder in `t`, with its use count.
///
/// Accumulator-passing, and every walker below it likewise: this runs
/// over whole modules -- 3,817 defs for the compiler itself -- and the
/// natural `List.cons x (recurse rest)` shape holds one native frame per
/// node, which is the exact pathology `codegen/decls.mo`'s
/// `extract_defs` and `codegen/qualify.mo`'s
/// `ambiguous_declared_names` document (and which Boehm then pays for
/// again on every collection, since it marks conservatively from the
/// whole stack).
///
/// Order is unspecified -- the accumulator reverses, and the report
/// sorts by count anyway.
#[partial]
pub def collect_binder_uses (ctors : HashMap String Bool) (borrows : HashMap String Bool) (t : Term) : List BinderUse :=
    collect_uses_term ctors borrows view_env_empty t List.empty

/// Collect a def's binders with its DECLARED parameter list in hand.
///
/// The leading lambda chain is not a flat list of `Def.params`: the
/// elaborator prepends one `__dict_<Class>` lambda per qualifying
/// constraint AFTER `Def.params` was built (`scope.mo`'s
/// `add_constraint_dict_params`), and a parameter's own body begins with
/// its remaining sibling parameters. Walking that chain here gives each
/// declared binder:
///
/// - its `declared` multiplicity (`Param.mult`) — always `many` since
///   the `!`/`?`/`%` prefix syntax was removed from the grammar;
/// - a `captured` count that does NOT treat the remaining parameter
///   lambdas as closures (`captured_uses_of_with_free`).
///
/// Nested binders (closures, let-bound values, match arms) are collected
/// afterwards by the ordinary walker, whose `captured` rule is correct
/// for them.
#[partial]
pub def collect_binder_uses_with_params (params : List Param) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (t : Term) : List BinderUse :=
    match collect_leading_uses params ctors borrows t List.empty {
        Pair.pair uses body =>
            List.append uses (collect_binder_uses ctors borrows body),
    }

#[partial]
def collect_leading_uses (params : List Param) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (t : Term) (acc : List BinderUse) : Pair (List BinderUse) Term :=
    match t {
        Term.ctx _loc inner => collect_leading_uses params ctors borrows inner acc,
        Term.lam b typ body =>
            if binder_is_hidden_param b then
                // A generated dictionary/implicit parameter: it is not a
                // declared param, so the affine rule must read it as
                // unannotated (`many` -> affine), never as linear.
                let u : BinderUse :=
                    leading_use ctors borrows b typ body Multiplicity.many 0 in
                collect_leading_uses params ctors borrows body (List.cons u acc)
            else
                match params {
                    List.empty => Pair.pair (List.reverse acc) t,
                    List.cons p rest =>
                        let u : BinderUse :=
                            leading_use ctors borrows b typ body
                                (param_mult_of p) (List.length rest) in
                        collect_leading_uses rest ctors borrows body (List.cons u acc),
                },
        _ => Pair.pair (List.reverse acc) t,
    }

/// One declared leading binder. `free` is the number of sibling parameter
/// lambdas at the front of `body` that are not closures.
def leading_use (ctors : HashMap String Bool) (borrows : HashMap String Bool) (b : Binder) (typ : Term) (body : Term) (declared : Multiplicity) (free : I64) : BinderUse :=
    let raw : I64 := uses_of 0 body in
    let own : I64 := owning_uses ctors borrows 0 body in
    { name := binder_ident b,
        kind := BinderKind.bk_lam,
        typ := typ,
        count := raw,
        borrowed := raw - borrow_aware_uses borrows 0 body,
        owning := own,
        moves := if typ_is_function typ then function_moves ctors borrows 0 body else own,
        ctor := Identifier.id "",
        pos := 0 - 1,
        view := false,
        declared := declared, init := Option.none,
        captured := captured_uses_of_with_free free 0 body }

/// A binder that is not one of a def's declared parameters: an implicit
/// `{A : Type}` binder (`BinderInfo.binder`/`level`) or a generated
/// `__dict_<Class>` dictionary parameter, both of which the elaborator
/// inserts around the declared chain.
pub def binder_is_hidden_param (b : Binder) : Bool :=
    if Bool.not (binder_is_explicit b) then true
    else
        match binder_name b {
            DebugName.named id => String.starts_with "__dict_" (show_identifier id),
            DebugName.unnamed => false,
        }

pub def view_env_empty : ViewEnv := { flags := List.empty, inherit := false }

/// The `lam` behind a beta-redex (`app (lam ...) arg`), peeled of `ctx`. A
/// `let` elaborates to exactly this shape, so it is where a binder's
/// view-ness is decided from its initializer.
pub struct Redex {
    binder : Binder,
    typ : Term,
    body : Term,
}

def as_redex (t : Term) : Option Redex :=
    match t {
        // The literal is bound to an annotated local first: a bare struct
        // literal in ARGUMENT position is the shape the Rust host's lowerer
        // mis-handles (`lower: UnresolvedAtom`), the same hazard AGENTS.md
        // records for the self-hosted backend.
        Term.lam b typ body =>
            let r : Redex := { binder := b, typ := typ, body := body } in
            Option.some r,
        Term.ctx _loc inner => as_redex inner,
        _ => Option.none,
    }

/// The shape of a do-bind's continuation: `app (app bind m) (lam x => rest)`.
/// `initializer` is `m`, the term `attribute_one` resolves `x`'s type from.
pub struct BindCont {
    initializer : Term,
    binder : Binder,
    typ : Term,
    body : Term,
}

#[partial]
def bind_continuation (callee : Term) (arg : Term) : Option BindCont :=
    match term_peel arg {
        Term.lam b typ body =>
            match term_peel callee {
                Term.app f m =>
                    if is_bind_head f then
                        let bc : BindCont :=
                            { initializer := m, binder := b, typ := typ, body := body } in
                        Option.some bc
                    else Option.none,
                _ => Option.none,
            },
        _ => Option.none,
    }

/// The head name of a call spine, peeling `ctx` and applications.
#[partial]
pub def spine_head_name (t : Term) : Option String :=
    match t {
        Term.ctx _loc inner => spine_head_name inner,
        Term.app callee _arg => spine_head_name callee,
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => Option.some (show_identifier id),
                DebugName.unnamed => Option.none,
            },
        _ => Option.none,
    }

/// A `Monad.bind` application. The parser's do-lowering spells the head
/// `Monad.bind`; `IO.bind`/`RawIO.bind` are accepted for a hand-written
/// bind. Deliberately NOT a bare `bind`: a user function of that name
/// could call its continuation any number of times, and the capture
/// exemption below is only sound for a once-per-execution bind.
pub def is_bind_head (t : Term) : Bool :=
    match spine_head_name t {
        Option.some n =>
            String.beq n "Monad.bind"
                || String.beq n "IO.bind" || String.beq n "RawIO.bind",
        Option.none => false,
    }

def callee_is_bind_app (callee : Term) : Bool :=
    match term_peel callee {
        Term.app f _m => is_bind_head f,
        _ => false,
    }

/// A do-bind's continuation lambda is not a closure: the IO bind runs it
/// once per execution, not many times. Raising the free budget by one makes
/// the capture walker cross that lambda without marking it a capture. Only
/// a `Term.lam` ARGUMENT of a `bind` application qualifies; the other
/// once-run lambda is a `let`'s, and `apply_free` covers that one. A lambda
/// in any other position is still a closure.
///
/// The exemption assumes a once-per-execution bind. A multi-shot Monad
/// (List's bind calls the continuation per element) would duplicate a
/// captured linear value; a Cell can only be produced in IO, so the
/// practical corpus is covered, and multi-shot linearity is part of the
/// deferred `Fiber`/M4 work.
def bind_free (free : I64) (callee : Term) (arg : Term) : I64 :=
    match term_peel arg {
        Term.lam _ _ _ => if callee_is_bind_app callee then free + 1 else free,
        _ => free,
    }

/// A lambda in CALLEE position runs exactly once: `app (lam x body) arg`
/// is the parser's own spelling of `let x := arg in body` (and of a
/// directly applied `fn x => body`). Its body is not a closure, so a free
/// variable there is not a capture -- the same reasoning as `bind_free`,
/// for the redex instead of the bind. Without this, every plain `let`
/// would make its continuations look like closures and a linear value
/// used after one would be `view_captured`.
def apply_free (free : I64) (callee : Term) : I64 :=
    match term_peel callee {
        Term.lam _ _ _ => free + 1,
        _ => free,
    }

/// The declared return type of the def a call's head names, when that head
/// is a global def. Anything computed (an `if`, a lambda application, a
/// local helper) answers `none` and the binder stays a hole.
def init_def_return (s : Scope) (m : Term) : Option Term :=
    match spine_head_name m {
        Option.some id =>
            scope_find_def_return_type (NamePath.mk (List.cons (Identifier.id id) List.empty)) s,
        Option.none => Option.none,
    }

/// The type of a DO-BIND binder, recovered from its initializer's declared
/// `IO` payload: `let c <- Cell.new 1` makes `c : Cell I64` even though the
/// source wrote no annotation.
#[partial]
def init_payload_type (s : Scope) (m : Term) : Option Term :=
    match init_def_return s m {
        Option.some ret => io_payload ret,
        Option.none => Option.none,
    }

/// The type of a PLAIN `let` binder: the initializer's value type.
///
/// Gated deliberately. The affine rule is enforced on attributed types, so
/// attributing every pure let would turn `let xs := List.map f ys` used
/// twice into an over-use error -- such binders are holes today and have
/// always failed open. Only a return type that mentions a linear/proof kind
/// is attributed, because that is the answer linearity depends on.
///
/// An `IO`/`RawIO`-headed return is NOT attributed: a plain let binds the
/// action, not its payload (`let a := Proc.read_line c` has type
/// `IO (Result ...)`), and unwrapping is the do-bind path's job.
def init_value_type (kinds : TypeKinds) (s : Scope) (m : Term) : Option Term :=
    match init_def_return s m {
        Option.some ret =>
            match io_payload ret {
                Option.some _payload => Option.none,
                Option.none =>
                    if mentions_linear_or_proof kinds ret
                    then Option.some ret
                    else Option.none,
            },
        Option.none => Option.none,
    }

#[partial]
def io_payload (t : Term) : Option Term :=
    match term_peel t {
        Term.app f arg =>
            match spine_head_name f {
                Option.some n =>
                    if String.beq n "IO" || String.beq n "RawIO"
                    then Option.some arg
                    else Option.none,
                Option.none => Option.none,
            },
        _ => Option.none,
    }

#[partial]
def collect_uses_term (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (t : Term) (acc : List BinderUse) : List BinderUse :=
    match t {
        Term.var _idx _dbg => acc,
        Term.var_macro _idx _dbg => acc,
        // A redex is a `let` (or any beta-redex): the argument is the
        // binder's initializer, and the binder holds a view exactly when
        // that initializer does. Handled BEFORE the plain `lam` arm so the
        // binder is reported once — and evaluated in the OUTER view
        // environment, because the initializer cannot see the binder.
        Term.app callee arg =>
            match bind_continuation callee arg {
                // `let x <- m; rest` desugars to
                // `app (app Monad.bind m) (lam x => rest)`. The first
                // argument is the binder's INITIALIZER: keep it so
                // `attribute_one` can recover `x`'s type from the callee's
                // declared `IO` payload. Without it a `Cell` bound in a
                // do-block has a hole type and every rule fails open.
                Option.some bc =>
                    let v : Bool := view_binder (expr_is_view borrows venv bc.initializer) venv in
                    let raw : I64 := uses_of 0 bc.body in
                    let own : I64 := owning_uses ctors borrows 0 bc.body in
                    let u : BinderUse :=
                        { name := binder_ident bc.binder,
                            kind := BinderKind.bk_lam,
                            typ := bc.typ,
                            count := raw,
                            borrowed := raw - borrow_aware_uses borrows 0 bc.body,
                            owning := own,
                            moves := if typ_is_function bc.typ then function_moves ctors borrows 0 bc.body else own,
                            ctor := Identifier.id "",
                            pos := 0 - 1,
                            view := v,
                            declared := binder_mult bc.binder,
                            init := Option.some bc.initializer,
                            captured := captured_uses_of 0 bc.body } in
                    collect_uses_term ctors borrows (view_push v venv) bc.body
                        (collect_uses_term ctors borrows venv callee (List.cons u acc)),
                Option.none =>
                    match as_redex callee {
                        Option.some r =>
                            let v : Bool := view_binder (expr_is_view borrows venv arg) venv in
                            let raw : I64 := uses_of 0 r.body in
                            let own : I64 := owning_uses ctors borrows 0 r.body in
                            let u : BinderUse :=
                                { name := binder_ident r.binder,
                                    kind := BinderKind.bk_let,
                                    typ := r.typ,
                                    count := raw,
                                    borrowed := raw - borrow_aware_uses borrows 0 r.body,
                                    owning := own,
                                    moves := if typ_is_function r.typ then function_moves ctors borrows 0 r.body else own,
                                    ctor := Identifier.id "",
                                    pos := 0 - 1,
                                    view := v,
                                    declared := binder_mult r.binder,
                                    init := Option.some arg,
                                    captured := captured_uses_of 0 r.body } in
                            collect_uses_term ctors borrows (view_push v venv) r.body
                                (collect_uses_term ctors borrows venv arg (List.cons u acc)),
                        Option.none =>
                            collect_uses_term ctors borrows venv arg (collect_uses_term ctors borrows venv callee acc),
                    },
            },
        Term.lam b typ body =>
            let v : Bool := view_binder false venv in
            let raw : I64 := uses_of 0 body in
            let own : I64 := owning_uses ctors borrows 0 body in
            let u : BinderUse :=
                { name := binder_ident b,
                    kind := BinderKind.bk_lam,
                    typ := typ,
                    count := raw,
                    borrowed := raw - borrow_aware_uses borrows 0 body,
                    owning := own,
                    moves := if typ_is_function typ then function_moves ctors borrows 0 body else own,
                    ctor := Identifier.id "",
                    pos := 0 - 1,
                    view := v,
                    declared := binder_mult b,
                    init := Option.none,
                    captured := captured_uses_of 0 body } in
            collect_uses_term ctors borrows (view_push v venv) body (List.cons u acc),
        // A non-explicit `pi` (the former `forall`) binds a TYPE variable.
        // It is erased before run time, so it is not a runtime binder and
        // never owns memory -- walk through it for the binders nested
        // inside, but do not report it. An explicit `pi` is entirely a
        // type position (rule 2): any `lam` nested inside a type is
        // likewise compile-time and reports nothing. The implicit case
        // still pushes one scope onto the view environment, or every index
        // below it would shift.
        Term.pi b _arg ret =>
            if Bool.not (binder_is_explicit b)
            then collect_uses_term ctors borrows (view_push false venv) ret acc
            else acc,
        Term.lit value => collect_uses_literal ctors borrows venv value acc,
        Term.ntv n => collect_uses_native ctors borrows venv n acc,
        Term.con c => collect_uses_con ctors borrows venv c acc,
        Term.sort _level => acc,
        Term.hole => acc,
        Term.quote_ _inner => acc,
        Term.ctx _loc inner => collect_uses_term ctors borrows venv inner acc,
        // Recurse, mirroring `collect_uses_con`/`collect_uses_native`:
        // a cubical argument can itself contain a binder reference.
        Term.cubical c => match c { { prim := _, args := args } => collect_uses_terms ctors borrows venv args acc },
        // Mirrors `collect_uses_literal`'s `match_` arm: visit the
        // scrutinee, then every minor -- a collector visits all of them
        // (unlike the counters above, there is no single arm "firing" to
        // pick between). `collect_uses_terms` already walks a plain
        // `List Term`, which `minors` is. The minors' binders arrive as
        // lambdas, so a view scrutinee sets `inherit` for that walk rather
        // than naming each binder.
        Term.elim e =>
            match e {
                { inductive := _, levels := _, params := _, indices := _,
                    motive := _, minors := minors, scrutinee := scrutinee } =>
                        let sv : Bool := view_binder (expr_is_view borrows venv scrutinee) venv in
                        let minor_env : ViewEnv := { flags := venv.flags, inherit := sv } in
                        collect_uses_terms ctors borrows minor_env (minor_bodies minors)
                            (collect_uses_term ctors borrows venv scrutinee acc),
            },
        // A projection collects its target's uses at the same view status:
        // projecting a view yields a view, so a binder bound from the
        // projection inherits the flag (`view_binder` consults it).
        Term.proj _ctor _idx target =>
            let v : Bool := view_binder (expr_is_view borrows venv target) venv in
            collect_uses_term ctors borrows (view_push v venv) target acc,
    }

/// Plain-`List Term` walk for `Term.cubical`'s `args` -- `collect_uses_opt_args`
/// is for `Con`/`Native`'s `List (Option Term)` instead.
#[partial]
def collect_uses_terms
    (ctors : HashMap String Bool)
    (borrows : HashMap String Bool)
    (venv : ViewEnv)
    (ts : List Term)
    (acc : List BinderUse) :
    List BinderUse :=
    match ts {
        List.empty => acc,
        List.cons t rest => collect_uses_terms ctors borrows venv rest (collect_uses_term ctors borrows venv t acc),
    }

#[partial]
def collect_uses_literal (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (l : Literal) (acc : List BinderUse) : List BinderUse :=
    match l {
        Literal.str _v => acc,
        Literal.char _v => acc,
        Literal.num _n _suf => acc,
        Literal.flt _t _suf => acc,
        Literal.if_ cond then_ else_ =>
            collect_uses_term ctors borrows venv else_ (collect_uses_term ctors borrows venv then_ (collect_uses_term ctors borrows venv cond acc)),
        Literal.match_ scrut cases =>
            let sv : Bool := view_binder (expr_is_view borrows venv scrut) venv in
            collect_uses_cases ctors borrows venv sv cases (collect_uses_term ctors borrows venv scrut acc),
        Literal.struct_lit fields _type_name => collect_uses_fields ctors borrows venv fields acc,
        Literal.struct_update base fields => collect_uses_fields ctors borrows venv fields (collect_uses_term ctors borrows venv base acc),
    }

#[partial]
def collect_uses_cases (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (scrut_view : Bool) (cases : List MatchCase) (acc : List BinderUse) : List BinderUse :=
    match cases {
        List.empty => acc,
        List.cons c rest => collect_uses_cases ctors borrows venv scrut_view rest (collect_uses_case ctors borrows venv scrut_view c acc),
    }

#[partial]
def collect_uses_case (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (scrut_view : Bool) (c : MatchCase) (acc : List BinderUse) : List BinderUse :=
    match c {
        MatchCase.mk name args body _fp _typ_name =>
            let n : I64 := List.length args in
            let with_args : List BinderUse := collect_case_args ctors borrows scrut_view name args 0 n body acc in
            collect_uses_term ctors borrows (view_push_args args scrut_view venv) body with_args,
    }

/// Pattern binders are pushed onto the local context left to right
/// (`prepend_typed`, `lang/typecheck/infer.mo:1299`), so the LAST one
/// ends up innermost at index 0 and the first sits at `n - 1`. Codegen
/// agrees from the other side: `bind_match_fields`
/// (`codegen/emit.mo:653`) reads field `i` for the `i`-th name in
/// written order. Getting this backwards silently attributes each
/// binder's count to a different binder, which is why it is spelled out
/// rather than inlined.
///
/// `view` is the scrutinee's view-ness: matching a view of a payload
/// yields views of its fields, so every binder this pattern binds is one.
#[partial]
def collect_case_args (ctors : HashMap String Bool) (borrows : HashMap String Bool) (view : Bool) (ctor : Identifier) (args : List Identifier) (i : I64) (n : I64) (body : Term) (acc : List BinderUse) : List BinderUse :=
    match args {
        List.empty => acc,
        List.cons nm rest =>
            let idx : I64 := n - 1 - i in
            let raw : I64 := uses_of idx body in
            let u : BinderUse :=
                { name := nm,
                    kind := BinderKind.bk_match,
                    typ := Term.hole,
                    count := raw,
                    borrowed := raw - borrow_aware_uses borrows idx body,
                    owning := owning_uses ctors borrows idx body,
                    ctor := ctor,
                    pos := i,
                    view := view,
                    declared := Multiplicity.many, init := Option.none,
                    captured := captured_uses_of idx body } in
            collect_case_args ctors borrows view ctor rest (i + 1) n body (List.cons u acc),
    }

#[partial]
def collect_uses_fields (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (fields : List StructLitField) (acc : List BinderUse) : List BinderUse :=
    match fields {
        List.empty => acc,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value => collect_uses_fields ctors borrows venv rest (collect_uses_term ctors borrows venv value acc),
            },
    }

#[partial]
def collect_uses_con (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (c : Con) (acc : List BinderUse) : List BinderUse :=
    match c {
        Con.mk _name _typ_name _num_args args => collect_uses_opt_args ctors borrows venv args acc,
    }

#[partial]
def collect_uses_native (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (n : Native) (acc : List BinderUse) : List BinderUse :=
    match n {
        Native.mk _native_name _num_args args => collect_uses_opt_args ctors borrows venv args acc,
    }

#[partial]
def collect_uses_opt_args (ctors : HashMap String Bool) (borrows : HashMap String Bool) (venv : ViewEnv) (args : List (Option Term)) (acc : List BinderUse) : List BinderUse :=
    match args {
        List.empty => acc,
        List.cons a rest =>
            match a {
                Option.some t => collect_uses_opt_args ctors borrows venv rest (collect_uses_term ctors borrows venv t acc),
                Option.none => collect_uses_opt_args ctors borrows venv rest acc,
            },
    }

// ─── Type attribution for match-arm binders ────────────────────────
//
// `collect_binder_uses` is a pure function of the term, so a match-arm
// binder comes back with `typ = Term.hole`: its type lives on the
// matched constructor, and reaching that needs a `Scope`. This layer is
// the scope-taking refinement, kept separate so the counter itself stays
// pure and testable without one.
//
// It matters more than it looks. On the compiler's own closure, 723 of
// the 2,419 over-used binders reported as unknown -- 30% of the number
// the whole experiment turns on, unattributed.

/// Fill in `typ` for every binder whose type the source left unwritten:
/// a `bk_let` from its initializer's value type, a `bk_lam` from the
/// callee's `IO` payload, a `bk_match` from its constructor. Leaves the
/// rest at `Term.hole`.
#[partial]
pub def attribute_binder_types (kinds : TypeKinds) (s : Scope) (us : List BinderUse) : List BinderUse :=
    List.reverse (attribute_binder_types_go kinds s us List.empty)

#[partial]
def attribute_binder_types_go (kinds : TypeKinds) (s : Scope) (us : List BinderUse) (acc : List BinderUse) : List BinderUse :=
    match us {
        List.empty => acc,
        List.cons u rest => attribute_binder_types_go kinds s rest (List.cons (attribute_one kinds s u) acc),
    }

/// `attribute_binder_types`, and then mark the binders whose type IS a view.
///
/// This is Phase E's classification (`plans/type-system/view-projection.md`
/// §7). `BinderUse.view` is what `affine.mo` reads to refuse a view escaping
/// into an owning position, and what `dropck.mo` reads to refuse one a drop
/// point; until now nothing set it for a `View`, because the only producer
/// was the deleted `Shared.get` and the provenance walk that recognised it.
///
/// Marking AFTER attribution is what makes it a type test: a binder's type
/// is often a hole until `attribute_one` recovers it from the initializer or
/// the constructor field, so classifying earlier would miss exactly the
/// binders that matter (`let v <- Cell.view c`).
///
/// It is a SEPARATE entry point rather than a change inside
/// `attribute_binder_types` because marking a binder a view changes what
/// the affine gate reports, and the attribution pass is also used by
/// report-only paths that must stay exactly as measured.
pub def attribute_binder_views (views : HashMap String Bool) (us : List BinderUse) : List BinderUse :=
    List.reverse (attribute_binder_views_go views us List.empty)

#[partial]
def attribute_binder_views_go (views : HashMap String Bool) (us : List BinderUse) (acc : List BinderUse) : List BinderUse :=
    match us {
        List.empty => acc,
        List.cons u rest =>
            attribute_binder_views_go views rest (List.cons (mark_view views u) acc),
    }

/// One binder: a view when its (now attributed) type is one, or when it
/// already was one — the provenance walk's answer is kept, never cleared.
def mark_view (views : HashMap String Bool) (u : BinderUse) : BinderUse :=
    if is_view_type views (BinderUse.typ u)
    then { u with view := true }
    else u

/// One binder. A binder with a written type already carries its
/// annotation and its declared multiplicity, and a `bk_match` binder is
/// resolved through its constructor -- or left unknown, which is the
/// honest answer whenever it cannot be. A match binder's `declared` comes
/// from the constructor FIELD's own `Param.mult` (`#[linear] struct`
/// fields), for the same reason its type does.
def attribute_one (kinds : TypeKinds) (s : Scope) (u : BinderUse) : BinderUse :=
    match BinderUse.kind u {
        // A do-bind binder (`let c <- Cell.new 1`) takes the callee's
        // declared `IO` payload; a plain `let` binder takes the value
        // itself, and only when it mentions a linear/proof kind. A written
        // type wins either way: for `let a : Assets <- Ref.get r` the
        // payload is the bare `A`, which would hide `Copy Assets`.
        BinderKind.bk_match =>
            match ctor_field_param s (BinderUse.ctor u) (BinderUse.pos u) {
                Option.some p =>
                    { u with typ := param_type_of p, declared := param_mult_of p },
                Option.none => u,
            },
        _ =>
            if Bool.not (type_unwritten u.typ) then u
            else match BinderUse.init u {
                Option.none => u,
                Option.some m =>
                    let found : Option Term :=
                        match BinderUse.kind u {
                            BinderKind.bk_let => init_value_type kinds s m,
                            _ => init_payload_type s m,
                        } in
                    match found {
                        Option.some t => { u with typ := t },
                        Option.none => u,
                    },
            },
    }

/// The binder's type was not written (`Term.hole`, possibly located).
def type_unwritten (t : Term) : Bool := match term_peel t {
    Term.hole => true,
    _ => false,
}

def param_type_of (p : Param) : Term := match p {
    Param.mk _name type_ _mult _default _attrs => type_,
}

def param_mult_of (p : Param) : Multiplicity := match p {
    Param.mk _name _type_ mult _default _attrs => mult,
}

/// The declared type of a constructor's `pos`-th field, when exactly one
/// inductive in scope declares that constructor.
///
/// **Exactly one, deliberately.** There is no by-constructor index, only
/// a scan, and a `struct`'s auto-generated constructor is always named
/// `mk` (`build_scope_struct`, `lang/scope.mo`) -- so `mk` matches every
/// struct in the whole loaded corpus. `scope_find_inductive_by_
/// constructor` would hand back whichever hash-bucket order found first,
/// which for `mk` is arbitrary, and scope.mo's own doc comment records
/// that exact ambiguity silently returning the WRONG field elsewhere.
/// Reporting `?` for an ambiguous constructor is a smaller lie than
/// reporting a confident wrong type name, and it keeps the measurement's
/// error in the one direction that cannot flatter the design.
///
/// The resolved type is the constructor's DECLARED field type, so a
/// generic constructor's field comes back as its uninstantiated type
/// parameter (`A`, not `ParseError`) -- instantiating it needs the
/// scrutinee's type, which is inference, not lookup. For a report that
/// groups by type head name that is the right trade: `A` is an honest
/// answer, and the compiler's own constructors are overwhelmingly
/// monomorphic.
/// The whole declared `Param` of a constructor's `pos`-th field. The
/// declared type is half of what attribution needs, and the declared
/// multiplicity is the other half: a match binder must inherit the
/// field's `!`/`?`/`%`, not default to `many`.
def ctor_field_param (s : Scope) (ctor : Identifier) (pos : I64) : Option Param :=
    if I64.lt pos 0 then Option.none
    else
        let con_mp : NamePath := NamePath.mk (List.cons ctor List.empty) in
        match scope_find_all_inductives_by_constructor con_mp s {
            List.empty => Option.none,
            List.cons ind rest =>
                match rest {
                    // Two or more inductives declare it -- see above.
                    List.cons _ _ => Option.none,
                    List.empty =>
                        match find_constructor_in_inductive ind con_mp {
                            Option.none => Option.none,
                            Option.some c =>
                                match c {
                                    InductConstructor.mk _name params _typ => nth_param params pos,
                                },
                        },
                },
        }

/// The `n`-th parameter. `Option.none` when the pattern binds more names
/// than the constructor declares fields -- which the checker rejects, but
/// this walk runs over elaborated terms and should not assume it never
/// sees one.
#[partial]
def nth_param (params : List Param) (n : I64) : Option Param :=
    match params {
        List.empty => Option.none,
        List.cons p rest =>
            if I64.beq n 0 then Option.some p else nth_param rest (n - 1),
    }

/// The `n`-th parameter's declared type. Kept as the type-only spelling
/// for the existing tests, defined through `nth_param`.
#[partial]
def nth_param_type (params : List Param) (n : I64) : Option Term :=
    match nth_param params n {
        Option.some p => Option.some (param_type_of p),
        Option.none => Option.none,
    }

// ─── Tests ─────────────────────────────────────────────────────────
//
// Every rule in this file's doc comment has a test below, because every
// one of them is a way to produce a plausible-looking wrong number.

def dbg_x : DebugName := DebugName.named (Identifier.id "x")

/// The `Binder` the tests build `Term.lam`s out of. Pre-R2b `Term.lam`
/// took the `DebugName` directly; now it takes a `Binder`.
def b_x : Binder := binder_explicit dbg_x

/// The constructor set the tests below resolve against: just `P`, the
/// one constructor they build terms out of. Real runs get this from
/// `ctor_name_set`.
def probe_ctors : HashMap String Bool := str_map_insert "P" true str_map_empty

/// `var 0` -- the binder itself, used once.
def t_var0 : Term := Term.var 0 dbg_x

/// A scope with one inductive, `P`, whose constructor `mkp` declares one
/// LINEAR field. Used to pin match-binder multiplicity attribution.
def linear_field_scope : Scope :=
    let p : Param := Param.mk (Identifier.id "x") Term.hole Multiplicity.linear Option.none List.empty in
    let con : InductConstructor :=
        InductConstructor.mk (NamePath.mk (List.cons (Identifier.id "mkp") List.empty))
            (List.cons p List.empty) Term.hole in
    let ind : Inductive :=
        Inductive.mk (NamePath.mk (List.cons (Identifier.id "P") List.empty))
            List.empty Term.hole (List.cons con List.empty) List.empty Visibility.package_private in
    let sd0 : ScopeData := scope_globals empty_scope in
    { empty_scope with scope := { sd0 with inductives := name_map_insert (NamePath.mk (List.cons (Identifier.id "P") List.empty)) ind sd0.inductives } }

#[test]
def test_lam_binder_carries_declared_mult : Bool :=
    let body : Term :=
        Term.lam (binder_named_mult (Identifier.id "x") Multiplicity.linear)
            Term.hole t_var0 in
    match collect_binder_uses probe_ctors str_map_empty body {
        List.cons u _rest =>
            match BinderUse.declared u {
                Multiplicity.linear => true,
                _ => false,
            },
        List.empty => false,
    }

#[test]
def test_def_params_carry_their_mult_into_the_collector : Bool :=
    let p : Param := Param.mk (Identifier.id "x") Term.hole Multiplicity.linear Option.none List.empty in
    let body : Term := Term.lam (binder_named (Identifier.id "x")) Term.hole t_var0 in
    match collect_binder_uses_with_params (List.cons p List.empty) probe_ctors str_map_empty body {
        List.cons u _rest =>
            match BinderUse.declared u {
                Multiplicity.linear => true,
                _ => false,
            },
        List.empty => false,
    }

#[test]
def test_a_dictionary_binder_does_not_shift_the_declared_param : Bool :=
    // The elaborator prepends `__dict_<Class>` lambdas AFTER `Def.params`
    // was built. A positional zip would hand the declared `!` to the
    // dictionary binder and leave the real parameter as `many`.
    let p : Param := Param.mk (Identifier.id "x") Term.hole Multiplicity.linear Option.none List.empty in
    let db := binder_named (Identifier.id "__dict_Copy") in
    let xb := binder_named (Identifier.id "x") in
    let body : Term :=
        Term.lam db Term.hole (Term.lam xb Term.hole (Term.var 0 dbg_x)) in
    let us : List BinderUse :=
        collect_binder_uses_with_params (List.cons p List.empty) probe_ctors str_map_empty body in
    match us {
        List.cons _ rest =>
            match rest {
                List.cons u _rest2 =>
                    match BinderUse.declared u {
                        Multiplicity.linear => true,
                        _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_a_sibling_parameter_is_not_a_capture : Bool :=
    // `def f (c : Cell) (a : I64) := ... c ...`: `c` is used inside the
    // `a` parameter lambda, which is not a closure.
    let p_c : Param := Param.mk (Identifier.id "c") Term.hole Multiplicity.linear Option.none List.empty in
    let p_a : Param := Param.mk (Identifier.id "a") Term.hole Multiplicity.many Option.none List.empty in
    let cb := binder_named (Identifier.id "c") in
    let ab := binder_named (Identifier.id "a") in
    let body : Term :=
        Term.lam cb Term.hole
            (Term.lam ab Term.hole (Term.var 1 (DebugName.named (Identifier.id "c")))) in
    match collect_binder_uses_with_params
        (List.cons p_c (List.cons p_a List.empty)) probe_ctors str_map_empty body {
        List.cons u _rest => I64.beq (BinderUse.captured u) 0,
        List.empty => false,
    }

#[test]
def test_match_binder_takes_field_mult : Bool :=
    let u : BinderUse :=
        { name := Identifier.id "x", kind := BinderKind.bk_match, typ := Term.hole,
            count := 1, owning := 1, ctor := Identifier.id "mkp", pos := 0,
            view := false, declared := Multiplicity.many, init := Option.none } in
    match attribute_binder_types type_kinds_empty linear_field_scope (List.cons u List.empty) {
        List.cons out _rest =>
            match BinderUse.declared out {
                Multiplicity.linear => true,
                _ => false,
            },
        List.empty => false,
    }

#[test]
def test_uses_of_counts_the_target : Bool :=
    I64.beq (uses_of 0 t_var0) 1

#[test]
def test_uses_of_ignores_other_indices : Bool :=
    I64.beq (uses_of 1 t_var0) 0

#[test]
def test_captured_uses_ignores_a_direct_use : Bool :=
    // `x` used in its own body is not a capture.
    I64.beq (captured_uses_of 0 t_var0) 0

#[test]
def test_captured_uses_counts_under_one_lambda : Bool :=
    // `fn _ => x`: the outer binder sits at index 1 inside one lambda.
    let body : Term := Term.lam binder_anon Term.hole (Term.var 1 dbg_x) in
    I64.beq (captured_uses_of 0 body) 1

#[test]
def test_match_arg_shift_is_not_a_capture : Bool :=
    // A match arm binds one name, so `x` is at index 1 -- a normal use,
    // because a match arm is not a closure.
    let no_fp : Option FieldPattern := Option.none in
    let no_typ : Option NamePath := Option.none in
    let case_ : MatchCase :=
        MatchCase.mk (Identifier.id "c") (List.cons (Identifier.id "a") List.empty)
            (Term.var 1 dbg_x) no_fp no_typ in
    let lit : Literal := Literal.match_ Term.hole (List.cons case_ List.empty) in
    I64.beq (captured_uses_of 0 (Term.lit lit)) 0

#[test]
def test_uses_of_sums_application_args : Bool :=
    // `x x` -- both halves run, so they sum.
    let t : Term := Term.app t_var0 t_var0 in
    I64.beq (uses_of 0 t) 2

#[test]
def test_uses_of_takes_max_across_if_branches : Bool :=
    // `if <unit> then x else x` -- only one arm runs. Rule 1.
    let t : Term := Term.lit (Literal.if_ Term.hole t_var0 t_var0) in
    I64.beq (uses_of 0 t) 1

#[test]
def test_uses_of_adds_if_condition_to_branch_max : Bool :=
    // `if x then x else x` -- the condition always runs on top of
    // whichever arm does.
    let t : Term := Term.lit (Literal.if_ t_var0 t_var0 t_var0) in
    I64.beq (uses_of 0 t) 2

#[test]
def test_uses_of_takes_max_across_match_arms : Bool :=
    // Two zero-binder arms, each using `x` once. Rule 1: one, not two.
    let no_fp : Option FieldPattern := Option.none in
    let no_args : List Identifier := List.empty in
    let arm1 : MatchCase := MatchCase.mk (Identifier.id "a") no_args t_var0 no_fp Option.none in
    let arm2 : MatchCase := MatchCase.mk (Identifier.id "b") no_args t_var0 no_fp Option.none in
    let arms : List MatchCase := List.cons arm1 (List.cons arm2 List.empty) in
    let t : Term := Term.lit (Literal.match_ Term.hole arms) in
    I64.beq (uses_of 0 t) 1

#[test]
def test_uses_of_shifts_past_match_arm_binders : Bool :=
    // One arm binding two names, whose body is `var 2`. Inside the body
    // the outer binder has moved from 0 to 2, so this IS a use of it.
    // The exact shift `subst.mo`'s own binder-depth test guards.
    let no_fp : Option FieldPattern := Option.none in
    let args : List Identifier :=
        List.cons (Identifier.id "a") (List.cons (Identifier.id "b") List.empty) in
    let body : Term := Term.var 2 dbg_x in
    let arm : MatchCase := MatchCase.mk (Identifier.id "c") args body no_fp Option.none in
    let arms : List MatchCase := List.cons arm List.empty in
    let t : Term := Term.lit (Literal.match_ Term.hole arms) in
    I64.beq (uses_of 0 t) 1

#[test]
def test_uses_of_shifts_past_lambda : Bool :=
    // `fn _ => var 1` -- one binder crossed, so index 1 inside is index
    // 0 outside.
    let t : Term := Term.lam binder_anon Term.hole (Term.var 1 dbg_x) in
    I64.beq (uses_of 0 t) 1

#[test]
def test_uses_of_ignores_lambda_annotation : Bool :=
    // The annotation mentions the binder, the body does not. A type
    // position consumes nothing. Rule 2.
    let t : Term := Term.lam binder_anon t_var0 Term.hole in
    I64.beq (uses_of 0 t) 0

#[test]
def test_uses_of_ignores_pi_entirely : Bool :=
    // A function type is compile-time on both sides. Rule 2.
    let t : Term := Term.pi binder_anon t_var0 t_var0 in
    I64.beq (uses_of 0 t) 0

#[test]
def test_uses_of_ignores_quoted_syntax : Bool :=
    // Quoted syntax is data; nothing inside it runs.
    let t : Term := Term.quote_ t_var0 in
    I64.beq (uses_of 0 t) 0

#[test]
def test_uses_of_sees_through_ctx : Bool :=
    // `Term.ctx` is a transparent wrapper -- depth 0, and the use inside
    // still counts.
    let loc : Location := Location.mk 0 1 1 in
    I64.beq (uses_of 0 (Term.ctx loc t_var0)) 1

#[test]
def test_uses_of_counts_constructor_args : Bool :=
    // Constructor argument slots all run, so they sum.
    let args : List (Option Term) :=
        List.cons (Option.some t_var0) (List.cons (Option.some t_var0) List.empty) in
    let c : Con := Con.mk (Identifier.id "P") (NamePath.mk (List.cons (Identifier.id "P") List.empty)) 2 args in
    I64.beq (uses_of 0 (Term.con c)) 2

#[test]
def test_uses_of_skips_unsaturated_constructor_slots : Bool :=
    let args : List (Option Term) :=
        List.cons (Option.some t_var0) (List.cons Option.none List.empty) in
    let c : Con := Con.mk (Identifier.id "P") (NamePath.mk (List.cons (Identifier.id "P") List.empty)) 2 args in
    I64.beq (uses_of 0 (Term.con c)) 1

#[test]
def test_collect_reports_one_binder_per_lambda : Bool :=
    // `fn x => fn y => var 0` -- two binders. The inner one is used
    // once; the outer one is never used, which is exactly the shape
    // affine-by-default must free automatically.
    let inner : Term := Term.lam b_x Term.hole (Term.var 0 dbg_x) in
    let t : Term := Term.lam b_x Term.hole inner in
    I64.beq (List.length (collect_binder_uses probe_ctors str_map_empty t)) 2

#[test]
def test_collect_records_an_unused_binder_as_zero : Bool :=
    // `fn x => <hole>` -- one binder, zero uses. Affine-legal (weakening
    // is admissible), and a release point under Milestone 3.
    let t : Term := Term.lam b_x Term.hole Term.hole in
    match collect_binder_uses probe_ctors str_map_empty t {
        List.cons u _rest => I64.beq (BinderUse.count u) 0,
        List.empty => false,
    }

#[test]
def test_collect_records_an_overused_binder : Bool :=
    // `fn x => x x` -- two uses. This is the shape that needs `Copy`.
    let body : Term := Term.app (Term.var 0 dbg_x) (Term.var 0 dbg_x) in
    let t : Term := Term.lam b_x Term.hole body in
    match collect_binder_uses probe_ctors str_map_empty t {
        List.cons u _rest => I64.beq (BinderUse.count u) 2,
        List.empty => false,
    }

#[test]
def test_collect_skips_implicit_pi_binders : Bool :=
    // An implicit-binder `pi` (the former `forall`) binds a type
    // variable: erased, never a runtime owner. The `lam` nested under it
    // is still reported.
    let inner : Term := Term.lam b_x Term.hole Term.hole in
    let t : Term := Term.pi (binder_binder (Identifier.id "x")) (Term.sort (SortLevel.concrete 0)) inner in
    I64.beq (List.length (collect_binder_uses probe_ctors str_map_empty t)) 1

// ─── Tests: type attribution ───────────────────────────────────────

def empty_scope : Scope :=
    { module_id := ModulePath.mk (List.cons (Identifier.id "probe") List.empty),
        scope := scope_data_empty,
        parent := Option.none,
        elaboration_pass := false }

def probe_param (name : String) (ty : String) : Param :=
    let ty_term : Term := Term.var (0 - 1) (DebugName.named (Identifier.id ty)) in
    Param.mk (Identifier.id name) ty_term Multiplicity.many Option.none List.empty

#[test]
def test_nth_param_type_picks_the_right_slot : Bool :=
    let ps : List Param :=
        List.cons (probe_param "a" "I64") (List.cons (probe_param "b" "String") List.empty) in
    match nth_param_type ps 1 {
        Option.some t =>
            match t {
                Term.var _idx dbg =>
                    match dbg {
                        DebugName.named id => Similar.similar id (Identifier.id "String"),
                        DebugName.unnamed => false,
                    },
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_nth_param_type_runs_off_the_end : Bool :=
    // A pattern binding more names than the constructor declares. The
    // checker rejects it, but this walk must not assume that.
    match nth_param_type (List.cons (probe_param "a" "I64") List.empty) 3 {
        Option.some _t => false,
        Option.none => true,
    }

#[test]
def test_attribute_leaves_lambda_binders_alone : Bool :=
    // A `bk_lam` binder already carries its annotation; attribution must
    // not overwrite it with a constructor lookup that was never asked
    // for.
    let annotated : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "I64")) in
    let u : BinderUse :=
        { name := Identifier.id "x", kind := BinderKind.bk_lam, typ := annotated,
            count := 1, owning := 1, ctor := Identifier.id "", pos := 0 - 1,
            view := false, declared := Multiplicity.many, init := Option.none } in
    match attribute_binder_types type_kinds_empty empty_scope (List.cons u List.empty) {
        List.cons out _rest =>
            match BinderUse.typ out {
                Term.var _idx dbg =>
                    match dbg {
                        DebugName.named id => Similar.similar id (Identifier.id "I64"),
                        DebugName.unnamed => false,
                    },
                _ => false,
            },
        List.empty => false,
    }

#[test]
def test_attribute_fails_closed_on_an_unknown_constructor : Bool :=
    // Nothing in scope declares `nope`, so the binder stays unknown
    // rather than acquiring a confident wrong type.
    let u : BinderUse :=
        { name := Identifier.id "f", kind := BinderKind.bk_match, typ := Term.hole,
            count := 2, owning := 2, ctor := Identifier.id "nope", pos := 0,
            view := false, declared := Multiplicity.many, init := Option.none } in
    match attribute_binder_types type_kinds_empty empty_scope (List.cons u List.empty) {
        List.cons out _rest =>
            match BinderUse.typ out {
                Term.hole => true,
                _ => false,
            },
        List.empty => false,
    }

#[test]
def test_collect_records_the_constructor_and_position : Bool :=
    // The two fields attribution runs on. Position is written order,
    // NOT the de-Bruijn index -- `b` is written second and sits at
    // index 0.
    let no_fp : Option FieldPattern := Option.none in
    let args : List Identifier :=
        List.cons (Identifier.id "a") (List.cons (Identifier.id "b") List.empty) in
    let arm : MatchCase := MatchCase.mk (Identifier.id "pair") args (Term.var 0 dbg_x) no_fp Option.none in
    let arms : List MatchCase := List.cons arm List.empty in
    let t : Term := Term.lit (Literal.match_ Term.hole arms) in
    match collect_binder_uses probe_ctors str_map_empty t {
        List.cons u _rest =>
            // The accumulator reverses, so `b` (written position 1)
            // comes back first, and it is the one the body uses.
            Similar.similar (BinderUse.ctor u) (Identifier.id "pair")
                && I64.beq (BinderUse.pos u) 1
                && I64.beq (BinderUse.count u) 1,
        List.empty => false,
    }

// ─── Tests: owning vs borrowing uses ───────────────────────────────

/// A constructor term with `n` slots filled by `t_var0`, for testing
/// that an owning store is recognised as one.
def con_of (args : List (Option Term)) : Term :=
    let nm : NamePath := NamePath.mk (List.cons (Identifier.id "P") List.empty) in
    Term.con (Con.mk (Identifier.id "P") nm 2 args)

#[test]
def test_owning_a_bare_body_is_a_move : Bool :=
    // The value a scope produces is moved out. One owning use.
    I64.beq (owning_uses probe_ctors str_map_empty 0 t_var0) 1

#[test]
def test_owning_ignores_a_call_argument : Bool :=
    // `f x` with `f` free -- passing to a function is a read, which a
    // borrow could serve. The head is a free var (idx sentinel), not
    // the target.
    let f : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "f")) in
    I64.beq (owning_uses probe_ctors str_map_empty 0 (Term.app f t_var0)) 0

#[test]
def test_owning_ignores_a_match_scrutinee : Bool :=
    // Matching inspects a value; it does not consume it.
    let no_fp : Option FieldPattern := Option.none in
    let arm : MatchCase := MatchCase.mk (Identifier.id "a") List.empty Term.hole no_fp Option.none in
    let t : Term := Term.lit (Literal.match_ t_var0 (List.cons arm List.empty)) in
    I64.beq (owning_uses probe_ctors str_map_empty 0 t) 0

#[test]
def test_owning_counts_a_constructor_field : Bool :=
    // Stored into a constructor: the value outlives the expression.
    let args : List (Option Term) := List.cons (Option.some t_var0) List.empty in
    I64.beq (owning_uses probe_ctors str_map_empty 0 (con_of args)) 1

#[test]
def test_owning_counts_both_constructor_fields : Bool :=
    // The same value stored twice. THIS is what genuinely needs
    // duplication -- no borrow discipline rescues it.
    let args : List (Option Term) :=
        List.cons (Option.some t_var0) (List.cons (Option.some t_var0) List.empty) in
    I64.beq (owning_uses probe_ctors str_map_empty 0 (con_of args)) 2

#[test]
def test_owning_counts_a_curried_constructor_argument : Bool :=
    // `P x` written as an application, not as saturated `Con.args`.
    // Multi-arg constructors are CURRIED, so this is the shape most
    // constructor stores actually arrive in -- misreading it as a call
    // argument would count an owning store as a free read.
    let empty_args : List (Option Term) := List.empty in
    let head : Term := con_of empty_args in
    I64.beq (owning_uses probe_ctors str_map_empty 0 (Term.app head t_var0)) 1

/// `probe_ctors` plus `"of"`, registered as a REAL constructor -- the
/// shape the borrow tests need to prove the override actually wins
/// over `head_is_ctor`, not just that `of` was never classified as a
/// constructor to begin with.
def probe_ctors_with_of : HashMap String Bool :=
    str_map_insert "of" true probe_ctors

/// What `shared_name_set` would compute for a scope where the `#[shared]`
/// type really is the only inductive declaring `of` -- built by hand here so
/// the owning-count tests below don't need a real `Scope` walk just to
/// exercise `head_is_shared_of`'s consumer side.
def probe_shared_of : HashMap String Bool :=
    str_map_insert "of" true
        (str_map_insert "Shared.of" true
            (str_map_insert "Shared.get" true str_map_empty))

/// The `#[shared]` marker, as `init/src/shared.mo` declares it.
def shared_attr : List Attribute :=
    List.cons (Attribute.mk (Identifier.id "shared") List.empty) List.empty

/// A `Scope` with a real `#[shared]` inductive (one constructor, `of`)
/// registered, for testing `shared_name_set` itself end-to-end.
def scope_with_shared : Scope :=
    let con : InductConstructor :=
        InductConstructor.mk (NamePath.mk (List.cons (Identifier.id "of") List.empty))
            List.empty Term.hole in
    let ind : Inductive :=
        Inductive.mk (NamePath.mk (List.cons (Identifier.id "Shared") List.empty))
            List.empty Term.hole (List.cons con List.empty) shared_attr Visibility.package_private in
    let sd0 : ScopeData := scope_globals empty_scope in
    { empty_scope with scope := { sd0 with inductives := name_map_insert (NamePath.mk (List.cons (Identifier.id "Shared") List.empty)) ind sd0.inductives } }

/// `<arg>`, spelled bare `of` -- the same spelling
/// `head_is_shared_of` checks first.
def of_of (arg : Term) : Term :=
    let head : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "of")) in
    Term.app head arg

#[test]
def test_shared_name_set_resolves_the_shared_type_by_attribute : Bool :=
    // `shared_name_set` walks a real `Scope` and finds the ONE inductive
    // carrying `#[shared]` -- both spellings its own constructor could be
    // written with come back registered, derived from the declaration's
    // name rather than a literal in this module.
    let s : HashMap String Bool := shared_name_set scope_with_shared in
    name_is_ctor s "of" && name_is_ctor s "Shared.of" && name_is_ctor s "Shared.get"

#[test]
def test_shared_name_set_ignores_a_shared_named_type_without_the_marker : Bool :=
    // The rename trap this replaces: a type merely NAMED `Shared` is not
    // the shared type. Recognition is the attribute, not the spelling.
    let con : InductConstructor :=
        InductConstructor.mk (NamePath.mk (List.cons (Identifier.id "of") List.empty))
            List.empty Term.hole in
    let ind : Inductive :=
        Inductive.mk (NamePath.mk (List.cons (Identifier.id "Shared") List.empty))
            List.empty Term.hole (List.cons con List.empty) List.empty Visibility.package_private in
    let sd0 : ScopeData := scope_globals empty_scope in
    let s : Scope := { empty_scope with scope := { sd0 with inductives := name_map_insert (NamePath.mk (List.cons (Identifier.id "Shared") List.empty)) ind sd0.inductives } } in
    let names : HashMap String Bool := shared_name_set s in
    not (name_is_shared names "of") && not (name_is_shared names "Shared.of")

#[test]
def test_shared_name_set_ignores_a_differently_named_marked_type : Bool :=
    // The other direction: an inductive named anything, carrying the
    // marker, IS recognized -- so the derived spelling follows the
    // declaration, not this module.
    let con : InductConstructor :=
        InductConstructor.mk (NamePath.mk (List.cons (Identifier.id "of") List.empty))
            List.empty Term.hole in
    let ind : Inductive :=
        Inductive.mk (NamePath.mk (List.cons (Identifier.id "Marked") List.empty))
            List.empty Term.hole (List.cons con List.empty) shared_attr Visibility.package_private in
    let sd0 : ScopeData := scope_globals empty_scope in
    let s : Scope := { empty_scope with scope := { sd0 with inductives := name_map_insert (NamePath.mk (List.cons (Identifier.id "Marked") List.empty)) ind sd0.inductives } } in
    let names : HashMap String Bool := shared_name_set s in
    name_is_shared names "of" && name_is_shared names "Marked.of"

#[test]
def test_shared_name_set_is_empty_with_no_shared_type_in_scope : Bool :=
    // Nothing carries `#[shared]` in scope, so nothing is a shared read --
    // fail closed, the same direction every other ambiguity in this module
    // fails.
    let s : HashMap String Bool := shared_name_set empty_scope in
    not (name_is_ctor s "of")

#[test]
def test_owning_a_shared_construction_is_a_read_not_a_store : Bool :=
    // `x` must NOT count as an owning use, even though `of`
    // is registered as a real constructor -- the whole point is that
    // the shared override wins over "any constructor head is a store".
    I64.beq (owning_uses probe_ctors_with_of probe_shared_of 0 (of_of t_var0)) 0

#[test]
def test_owning_a_value_shared_twice_is_still_free : Bool :=
    // `f (x); g (x)` -- x used twice, ZERO owning
    // uses either time. This is the property the shared type exists to
    // buy: a shared value may be read any number of times without
    // becoming a duplication cost. Reuses `con_of` purely as a wrapper
    // that visits two independent subterms in owning field positions --
    // each subterm's OWN `Term.app` case still computes its `arg_pos`
    // fresh, ignoring the outer context, so this exercises exactly the
    // same code path `test_owning_counts_both_constructor_fields` does,
    // with `of_of t_var0` in place of a bare `t_var0`.
    let args : List (Option Term) :=
        List.cons (Option.some (of_of t_var0)) (List.cons (Option.some (of_of t_var0)) List.empty) in
    I64.beq (owning_uses probe_ctors_with_of probe_shared_of 0 (con_of args)) 0

#[test]
def test_owning_an_unrelated_types_of_is_not_misclassified_as_shared : Bool :=
    // The false positive `head_is_shared_of` used to have: some OTHER
    // type also declares a bare `of` constructor (registered in `ctors`
    // exactly like `Shared.of` would be), but the shared type is not in
    // scope here (`shareds` is empty). This must count as an ordinary
    // owning constructor store, not a free shared read.
    I64.beq (owning_uses probe_ctors_with_of str_map_empty 0 (of_of t_var0)) 1

/// `Path.of x` — a dotted `of` that is NOT the shared type's, as a DEF on
/// another type (`std/path.mo`), so `shared_name_set`'s sole-`of`
/// guard cannot see it. Found for real in `cli/src/main.mo` (4 sites)
/// by the Phase 3 corpus sweep: the last-dotted-segment fallback
/// stripped `Path.of` to `of` and excused 4 real uses as shared reads.
def path_of_of (arg : Term) : Term :=
    let head : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "Path.of")) in
    Term.app head arg

#[test]
def test_a_dotted_of_from_another_type_is_not_a_shared_read : Bool :=
    // The fail-open hole `name_is_shared` closes: a dotted spelling the
    // shared set does not hold VERBATIM is not a shared read, even though
    // its last dotted segment is `of`. `Path.of x` must count x.
    name_is_shared probe_shared_of "of"
        && name_is_shared probe_shared_of "Shared.of"
        && not (name_is_shared probe_shared_of "Path.of")
        && I64.beq (borrow_aware_uses probe_shared_of 0 (path_of_of t_var0)) 1
        // Positive control in the same breath: the REAL bare spelling
        // still excuses the use, so this test fails if the exact match
        // ever over-corrects into missing genuine shared reads.
        && I64.beq (borrow_aware_uses probe_shared_of 0 (of_of t_var0)) 0

/// `<arg>` spelled type-qualified, the form a real dotted
/// reference carries in an elaborated term — the spelling the ctor set
/// must hold for `name_is_ctor`'s exact match to keep finding it.
def shared_of_dotted (arg : Term) : Term :=
    let head : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "Shared.of")) in
    Term.app head arg

#[test]
def test_a_dotted_of_from_another_type_is_not_a_ctor : Bool :=
    // `name_is_ctor`'s own fail-open hole, closed the same way as the
    // borrow one above: `Path.of` is a def on another type, so it must
    // not inherit `Shared`'s bare `of` — or a binder read once and
    // handed to `Path.of` once reports `value_used_after_move`, the one
    // diagnostic that says no borrow can fix it, when a borrow is
    // exactly the fix.
    //
    // The set is built by the REAL `ctor_name_set` over a scope with a
    // `Shared` inductive, so the two positive assertions also pin the
    // registration this fix relies on: bare `of` and type-qualified
    // `Shared.of` both present, `Path.of` absent.
    let s : HashMap String Bool := ctor_name_set scope_with_shared in
    name_is_ctor s "of"
        && name_is_ctor s "Shared.of"
        && not (name_is_ctor s "Path.of")
        // End to end through the owning walk: `Path.of`'s argument is an
        // ordinary call argument, not a constructor store.
        && I64.beq (owning_uses s probe_shared_of 0 (path_of_of t_var0)) 0
        // Positive control: a REGISTERED dotted spelling still counts as
        // a store, so exact matching has not over-corrected into missing
        // the type-qualified references the registration exists for.
        && I64.beq (owning_uses s str_map_empty 0 (shared_of_dotted t_var0)) 1

#[test]
def test_owning_takes_max_across_branches : Bool :=
    // Moved out on both arms, but only one arm runs. One owning use,
    // so this is still affine-legal.
    let t : Term := Term.lit (Literal.if_ Term.hole t_var0 t_var0) in
    I64.beq (owning_uses probe_ctors str_map_empty 0 t) 1

#[test]
def test_owning_separates_the_read_from_the_move : Bool :=
    // `if x then x else <hole>` -- read as the condition, moved out on
    // one arm. One owning use: borrowable, one move. The distinction
    // the whole section exists to draw.
    let t : Term := Term.lit (Literal.if_ t_var0 t_var0 Term.hole) in
    I64.beq (uses_of 0 t) 2 && I64.beq (owning_uses probe_ctors str_map_empty 0 t) 1

#[test]
def test_collect_records_owning_uses : Bool :=
    // `fn x => P x x` -- used twice, and both are owning stores.
    let empty_args : List (Option Term) := List.empty in
    let head : Term := con_of empty_args in
    let body : Term := Term.app (Term.app head (Term.var 0 dbg_x)) (Term.var 0 dbg_x) in
    let t : Term := Term.lam b_x Term.hole body in
    match collect_binder_uses probe_ctors str_map_empty t {
        List.cons u _rest => I64.beq (BinderUse.count u) 2 && I64.beq (BinderUse.owning u) 2,
        List.empty => false,
    }

// ─── Tests: borrow-aware use counting ──────────────────────────────

#[test]
def test_borrow_aware_uses_excuses_a_direct_borrow : Bool :=
    // `x` -- uses_of says 1, but the use is free.
    I64.beq (borrow_aware_uses probe_shared_of 0 (of_of t_var0)) 0
        && I64.beq (uses_of 0 (of_of t_var0)) 1

#[test]
def test_borrow_aware_uses_counts_a_use_nested_in_a_borrow : Bool :=
    // `(f x)` -- x is consumed to BUILD the borrowed value,
    // so it still counts. Excusing it would hide a real double-use.
    let f : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "f")) in
    I64.beq (borrow_aware_uses probe_shared_of 0 (of_of (Term.app f t_var0))) 1

#[test]
def test_borrow_aware_uses_counts_without_a_borrow_type : Bool :=
    // No `Shared` in scope, so a bare `of` head is an ordinary
    // constructor call and the argument is a real use. Fail closed.
    I64.beq (borrow_aware_uses str_map_empty 0 (of_of t_var0)) 1

#[test]
def test_the_branch_result_of_a_borrow_is_borrowed : Bool :=
    // `(if c then x else x)` -- whichever arm runs IS the
    // value being borrowed.
    let inner : Term := Term.lit (Literal.if_ Term.hole t_var0 t_var0) in
    I64.beq (borrow_aware_uses probe_shared_of 0 (of_of inner)) 0

#[test]
def test_collect_records_borrowed_uses : Bool :=
    // `f (x); g (x)` -- two uses, both borrows:
    // count 2, borrowed 2, budget zero. The number the affine gate
    // actually compares against.
    let args : List (Option Term) :=
        List.cons (Option.some (of_of t_var0)) (List.cons (Option.some (of_of t_var0)) List.empty) in
    let t : Term := Term.lam b_x Term.hole (con_of args) in
    match collect_binder_uses probe_ctors_with_of probe_shared_of t {
        List.cons u _rest =>
            I64.beq (BinderUse.count u) 2
                && I64.beq (BinderUse.borrowed u) 2
                && I64.beq (BinderUse.owning u) 0,
        List.empty => false,
    }

/// `<arg>` as an elaborated application.
def shared_get_app (arg : Term) : Term :=
    Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "Shared.get"))) arg

/// `<arg>` as an elaborated application (the re-wrap case).
def shared_of_app (arg : Term) : Term :=
    Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "Shared.of"))) arg

/// `let <name> := <init> in <body>` — the beta-redex shape elaboration
/// produces for a `let`.
def let_of (name : String) (init : Term) (body : Term) : Term :=
    Term.app (Term.lam (binder_named (Identifier.id name)) Term.hole body) init

/// One `P` store of `t` (the constructor `probe_ctors` knows).
def store_of (t : Term) : Term :=
    con_of (List.cons (Option.some t) (List.cons (Option.none) List.empty))

/// `b`, a free reference used as the `Shared` payload.
def t_free_b : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "b"))

#[test]
def test_a_let_bound_view_is_marked : Bool :=
    // `let v := b in f v` — the binder is a view, and reading
    // it is not an owning use.
    let t : Term := let_of "v" (shared_get_app t_free_b) (Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "f"))) t_var0) in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest => BinderUse.view u && I64.beq (BinderUse.owning u) 0,
        List.empty => false,
    }

#[test]
def test_a_let_bound_view_used_as_a_store_is_an_owning_use : Bool :=
    // `let v := b in P.mk v` — still a view, but now with an
    // owning use, which is what `borrowed_value_escapes` gates on.
    let t : Term := let_of "v" (shared_get_app t_free_b) (store_of t_var0) in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest => BinderUse.view u && I64.gt (BinderUse.owning u) 0,
        List.empty => false,
    }

#[test]
def test_list_literal_cons_spellings : Bool :=
    name_is_list_literal_cons "FromListLiteral.cons"
        && name_is_list_literal_cons "FromListLiteral_List_cons"
        && name_is_list_literal_cons "init.prelude.FromListLiteral_List_cons"
        && Bool.not (name_is_list_literal_cons "List.cons")
        && name_is_list_literal_cons "init.prelude.FromListLiteral.cons"
        && Bool.not (name_is_list_literal_cons "Foo.cons")
        && Bool.not (name_is_list_literal_cons "MyFromListLiteral.cons")
        && Bool.not (name_is_list_literal_cons "FromListLiteral_List_empty")

#[test]
def test_a_binder_from_an_ordinary_initializer_is_not_a_view : Bool :=
    // The control: the same shape with a plain initializer. Nothing is a
    // view, so the escape rule never fires.
    let t : Term := let_of "v" t_free_b (store_of t_var0) in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest => Bool.not (BinderUse.view u),
        List.empty => false,
    }

#[test]
def test_a_view_alias_stays_a_view : Bool :=
    // `let v := b in let w := v in P.mk w` — the alias of a
    // view is a view, which is why provenance is carried through the
    // environment rather than read off each binder's own initializer.
    let inner : Term := let_of "w" t_var0 (store_of t_var0) in
    let t : Term := let_of "v" (shared_get_app t_free_b) inner in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u1 rest =>
            match rest {
                List.cons u2 _ => BinderUse.view u1 && BinderUse.view u2,
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_rewrapping_a_view_keeps_it_a_view : Bool :=
    // `let v := b in let h := v in ...` — a re-wrap
    // names the same payload again; it does not create an owner.
    let inner : Term := let_of "h" (shared_of_app t_var0) t_var0 in
    let t : Term := let_of "v" (shared_get_app t_free_b) inner in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u1 rest =>
            match rest {
                List.cons u2 _ => BinderUse.view u1 && BinderUse.view u2,
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_a_fresh_call_is_not_a_view : Bool :=
    // `f (b)` is an ordinary CALL, which produces a fresh
    // value: storing or returning its result is fine. Only
    // value-preserving shapes carry the view (`List.map` rebuilds).
    let applied : Term :=
        Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "f"))) (shared_get_app t_free_b) in
    Bool.not (expr_is_view probe_shared_of view_env_empty applied)
        // Positive control: the get itself IS a view...
        && expr_is_view probe_shared_of view_env_empty (shared_get_app t_free_b)
        // ... and a `Shared.of` re-wrap keeps it one.
        && expr_is_view probe_shared_of view_env_empty (shared_of_app (shared_get_app t_free_b))

#[test]
def test_a_match_on_a_view_binds_views : Bool :=
    // Matching a `Shared.get` result yields views of the fields.
    let scrut : Term := shared_get_app t_free_b in
    let case : MatchCase :=
        MatchCase.mk (Identifier.id "P") (List.cons (Identifier.id "fld") List.empty) t_var0 Option.none Option.none in
    let lit : Literal := Literal.match_ scrut (List.cons case List.empty) in
    // `Literal.match_` is reached through `Term.lit`.
    let t : Term := Term.lit lit in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest => BinderUse.view u,
        List.empty => false,
    }

/// A function type, for the move-count tests.
def fn_type : Term := Term.pi (binder_explicit (DebugName.named (Identifier.id "x"))) Term.hole Term.hole

/// A FREE variable, for use as a function's argument: `t_var0` is the
/// binder itself, which would count as a move of `f`, not an argument use.
def t_free_a : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "a"))

#[test]
def test_a_function_binder_may_be_called_any_number_of_times : Bool :=
    // `f a` twice: two CALLS, zero moves. Calling a closure reads it, so
    // the closure is never transferred and its env is never duplicated.
    let f_var : Term := Term.var 0 (DebugName.named (Identifier.id "f")) in
    let body : Term :=
        Term.app (Term.app f_var t_free_a) (Term.app f_var t_free_a) in
    let t : Term := Term.lam (binder_named (Identifier.id "f")) fn_type body in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest =>
            I64.beq (BinderUse.count u) 2 && I64.beq (BinderUse.moves u) 0,
        List.empty => false,
    }

#[test]
def test_a_function_binder_may_be_passed_on_once : Bool :=
    // `List.map f tail`'s shape: call `f` once, pass `f` on once. One move,
    // which is affine-legal -- the reason function values do not need
    // `Copy (A -> B)`.
    let f_var : Term := Term.var 0 (DebugName.named (Identifier.id "f")) in
    let g_free : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "g")) in
    let body : Term :=
        Term.app (Term.app f_var t_free_a) (Term.app g_free f_var) in
    let t : Term := Term.lam (binder_named (Identifier.id "f")) fn_type body in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest =>
            I64.beq (BinderUse.count u) 2 && I64.beq (BinderUse.moves u) 1,
        List.empty => false,
    }

#[test]
def test_a_function_binder_passed_on_twice_is_two_moves : Bool :=
    // Two transfers of one closure: it would have to be duplicated, and a
    // closure owns its captured environment. This is the case the rule
    // exists to reject.
    let f_var : Term := Term.var 0 (DebugName.named (Identifier.id "f")) in
    let g_free : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "g")) in
    let h_free : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "h")) in
    let body : Term :=
        Term.app (Term.app g_free f_var) (Term.app h_free f_var) in
    let t : Term := Term.lam (binder_named (Identifier.id "f")) fn_type body in
    match collect_binder_uses probe_ctors probe_shared_of t {
        List.cons u _rest => I64.beq (BinderUse.moves u) 2,
        List.empty => false,
    }

#[test]
def test_collect_separates_a_borrow_from_a_real_use : Bool :=
    // `f (x); P x` -- one borrow, one owning store. Borrowed
    // 1 of 2 uses; budget 1, which is affine-legal.
    let args : List (Option Term) :=
        List.cons (Option.some (of_of t_var0)) (List.cons (Option.some t_var0) List.empty) in
    let t : Term := Term.lam b_x Term.hole (con_of args) in
    match collect_binder_uses probe_ctors_with_of probe_shared_of t {
        List.cons u _rest =>
            I64.beq (BinderUse.count u) 2
                && I64.beq (BinderUse.borrowed u) 1
                && I64.beq (BinderUse.owning u) 1,
        List.empty => false,
    }

#[test]
def test_borrowed_is_branch_consistent : Bool :=
    // One arm over-uses `x` for real (`x x`), the other only borrows
    // it. The borrowed count must NOT offset the over-using arm:
    // budget is max(2, 1-1) = 2, not max(2,1) - max(0,1) = 1. This is
    // the difference-between-walks design earning its keep -- a
    // separately per-branch-maxed borrowed count would let this
    // binder through the affine gate.
    let over : Term := Term.app (Term.var 0 dbg_x) (Term.var 0 dbg_x) in
    let branches : Term := Term.lit (Literal.if_ Term.hole over (of_of t_var0)) in
    let t : Term := Term.lam b_x Term.hole branches in
    match collect_binder_uses probe_ctors_with_of probe_shared_of t {
        List.cons u _rest =>
            I64.beq (BinderUse.count u) 2 && I64.beq (BinderUse.borrowed u) 0,
        List.empty => false,
    }

// ─── Tests: inline view escapes (S1) ───────────────────────────────

/// `arg`, the projection whose result is a borrowed view.
def get_of (arg : Term) : Term :=
    Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "Shared.get"))) arg

/// `Thing`, the payload type an escape test expects.
def thing_type : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "Thing"))

/// `Shared Thing`, the annotation a handle parameter carries.
def shared_thing : Term :=
    Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "Shared"))) thing_type

def is_named_var (nm : String) (t : Term) : Bool :=
    match term_peel t {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => String.beq (show_identifier id) nm,
                DebugName.unnamed => false,
            },
        _ => false,
    }

/// `Pair.pair <first> x`, the store shape every probe below uses.
def store_then_use (first : Term) : Term :=
    con_of (List.cons (Option.some first) (List.cons (Option.some t_var0) List.empty))

#[test]
def test_an_inline_view_stored_in_a_constructor_escapes : Bool :=
    // `Pair.pair ((x)) x`, x : Thing -- probe 2 of
    // the plan. The binder rule has no binder to blame, so only this walk
    // can report it.
    let t : Term := Term.lam b_x thing_type (store_then_use (get_of (of_of t_var0))) in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.cons v rest =>
            List.is_empty rest
                && String.beq (show_identifier (InlineViewEscape.name v)) "x"
                && is_named_var "Thing" (InlineViewEscape.payload v),
        List.empty => false,
    }

#[test]
def test_an_inline_get_of_a_bound_handle_escapes_with_its_payload : Bool :=
    // `h` where `h : Shared Thing`: the payload type comes from
    // the handle's own annotation. A Copy payload is exempt, so getting
    // this type right is what keeps `Clone`'s instances accepted.
    let fields : List (Option Term) :=
        List.cons (Option.some (get_of t_var0)) (List.cons (Option.some t_var0) List.empty) in
    let t : Term := Term.lam b_x shared_thing (con_of fields) in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.cons v rest =>
            List.is_empty rest && is_named_var "Thing" (InlineViewEscape.payload v),
        List.empty => false,
    }

#[test]
def test_an_inline_view_returned_is_an_escape : Bool :=
    // The value a scope produces is an owning position.
    let t : Term := Term.lam b_x thing_type (get_of (of_of t_var0)) in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.cons _ _ => true,
        List.empty => false,
    }

#[test]
def test_a_closure_returning_a_view_escapes : Bool :=
    // `fn _ => (x)`: a closure's body is the value it
    // produces, so `List.map` over it would store views. `x` sits at index
    // 1 under the closure's own binder.
    let x1 : Term := Term.var 1 dbg_x in
    let closure : Term := Term.lam binder_anon Term.hole (get_of (of_of x1)) in
    let t : Term := Term.lam b_x thing_type closure in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.cons v rest =>
            List.is_empty rest && is_named_var "Thing" (InlineViewEscape.payload v),
        List.empty => false,
    }

#[test]
def test_an_inline_view_in_a_list_literal_escapes : Bool :=
    // `[(x)]` desugars to a `FromListLiteral.cons`
    // spine, whose arguments are owning stores (since #274).
    let cons_head : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "FromListLiteral.cons")) in
    let empty : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "FromListLiteral.empty")) in
    let body : Term := Term.app (Term.app cons_head (get_of (of_of t_var0))) empty in
    let t : Term := Term.lam b_x thing_type body in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.cons _ _ => true,
        List.empty => false,
    }

#[test]
def test_a_rewrapped_inline_view_escapes : Bool :=
    // `((x))` names the same payload again
    // (`expr_is_view`'s re-wrap rule), so storing it is still storing a
    // view of that payload.
    let t : Term := Term.lam b_x thing_type (store_then_use (of_of (get_of (of_of t_var0)))) in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.cons v rest =>
            List.is_empty rest && is_named_var "Thing" (InlineViewEscape.payload v),
        List.empty => false,
    }

#[test]
def test_an_inline_view_passed_as_an_argument_is_not_an_owning_use : Bool :=
    // An ordinary call argument is a read. Closing that (probe B, a write
    // through an inline view) is S2's callee-directed judgement, not this
    // walk's; pinning the limit keeps the two from drifting together.
    let keep : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "keep")) in
    let t : Term := Term.lam b_x thing_type (Term.app keep (get_of (of_of t_var0))) in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.empty => true,
        List.cons _ _ => false,
    }

#[test]
def test_a_bare_view_variable_is_left_to_the_binder_rule : Bool :=
    // `Pair.pair x x` holds no inline `Shared.get`: the binder rule
    // reports the escape once, and reporting it here as well would double
    // every bound-view diagnostic.
    let fields : List (Option Term) :=
        List.cons (Option.some t_var0) (List.cons (Option.some t_var0) List.empty) in
    let t : Term := Term.lam b_x shared_thing (con_of fields) in
    match inline_view_escapes probe_ctors probe_shared_of t {
        List.empty => true,
        List.cons _ _ => false,
    }
