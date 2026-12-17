/// Structural termination checking for recursive definitions.
///
/// A port of the reference implementation in `rust/core/src/eval/termination.rs`
/// (the host's `check_termination_all`), reached from the same point in the
/// pipeline: once a module's declarations have been checked, each of that
/// module's own `def`s is verified to recurse only on a *structural subterm* of
/// one of its formal parameters. A recursive call that cannot be shown to
/// decrease something is an error unless the def carries `#[terminating]`,
/// `#[partial]` or `#[decreasing ...]`.
///
/// Before this module, both attributes parsed and were ignored self-hosted --
/// `#[terminating] def loop (x : I64) : I64 := loop x` checked clean while the
/// host rejected it. The two compilers now agree, and both attributes mean here
/// exactly what they mean there.
///
/// Four things about this port are worth knowing before reading it, because
/// three are deviations from the reference and all four are load-bearing:
///
/// * **Mutual groups come from mutual reachability, not Tarjan.** A group is
///   the set of defs that all reach each other, which is exactly a strongly
///   connected component of more than one member -- mutual reachability is an
///   equivalence relation, so its classes *are* the SCCs. Computing them
///   directly costs one transitive closure per def and threads no mutable
///   index/lowlink state, which a pure language cannot carry through a `List`
///   walk anyway. The partition is identical to the reference's.
/// * **Diagnostics accumulate instead of failing fast.** The reference returns
///   `Err` at the first bad def (`?`); this returns one message per bad def,
///   which is the convention `check_module_with_scope`'s own per-decl walk
///   already follows. The *set* of failing defs is the same either way. The
///   message *text* is the reference's `Display` output character for
///   character, down to its em dash; `render_diag` below adds the `error: `
///   prefix that every other diagnostic in that walk gets from
///   `render_type_error`, so the two compilers' output for the same bad def is
///   line for line the same.
/// * **Names are compared as rendered strings.** Identifiers cannot contain
///   `.` or `:`, so `show_identifier`/`show_name_path` are injective, and
///   comparing on them sidesteps `Identifier`/`NamePath` identity entirely.
///   This is also what the reference does -- `recursion_name` takes a qualified
///   name's *name half* and compares that, deliberately over-approximating so
///   the check errs toward rejecting rather than accepting.
/// * **A constrained def's term is not shaped like its call sites.** Its
///   leading `Term.lam`s include the `__dict_<Class>` binders
///   `add_constraint_dict_params` prepends (`lib::scope`), while a recursive
///   call site passes no dictionary -- those are inserted far later, in codegen.
///   The reference has the mirror-image problem and solves it by skipping
///   implicit `Par::I` parameters. `extract_params` and `drop_leading_dict_args`
///   below drop that same leading run from both sides, so a def's declared
///   parameters line up with its call sites' arguments exactly as they do there.
///
/// One residual hole is inherited rather than introduced, and is left as the
/// reference leaves it: neither walk descends into a `Literal.struct_lit` /
/// `struct_update`'s field values, so a recursive call written *only* inside a
/// struct literal is invisible to the checker. Struct literals are desugared
/// before this runs, so nothing in the corpus reaches that shape.
///
/// The comparison on name halves is safe specifically because this runs on ONE
/// module's own declarations, before any qualification: `check_module_with_scope`
/// is reached from `elaborate_loaded_modules`, whose `target_decls` is
/// `main_module.decl_list` (`lang/module.mo`), and the pass that rewrites names
/// to `module.path::name` is `qualify_modules` in `codegen/qualify.mo` -- a
/// codegen pass, downstream of every check. Within one module no two defs share a
/// name, so discarding the qualifier (as `recursion_name` does) cannot conflate
/// two of them.
///
/// That precondition is load-bearing, and one caller can violate it:
/// `elaborate_loaded_modules` with `check_deps=true` passes the whole
/// dependency closure. Measured 2026-09-23, that reports 188 spurious `No
/// recursive parameters found for '__Dict_...'` diagnostics across 7 of 18
/// `slow_tests/typecheck_init_tests.mo` tests -- the promoted dictionary
/// defs of every module in the closure collide on their bare names, and a
/// group of two with no formal parameters is an error by the reference's
/// own rule. `check_deps` stays `false` everywhere; see
/// `plans/bootstrapping/check-deps-memory-blowup.md`.

use lang::types {
    AttrArg, Attribute, DebugName, Decl, Def, Identifier, MatchCase, Term,
    TerminationMode,
    attr_args, binder_name, binder_named, has_attr, if_, match_, package_private, show_identifier, show_name_path,
}
use lib::pretty {show_term}

// ---------------------------------------------------------------- strings

/// `s` with everything up to and including its last `::` removed: the NAME half
/// of a possibly module-qualified reference, which is the half the reference
/// implementation compares.
def strip_module_qualifier (s : String) : String :=
    let n := String.length s in
    let idx := last_sep_index s 0 n (0 - 1) in
    if I64.lt idx 0 then s
    else String.slice s (I64.add idx 2) (I64.sub (I64.sub n idx) 2)

/// The index of the last `::` in `s`, scanning to `n`, or `found` (started at
/// -1) when there is none. Hand-rolled rather than `String.find_last`: that
/// exists in `init.string` but is not `pub`, and a left-to-right scan that
/// remembers its last hit is the same thing without reaching into a library
/// this module has no other reason to depend on.
#[partial]
def last_sep_index (s : String) (i : I64) (n : I64) (found : I64) : I64 :=
    if I64.gt (I64.add i 2) n then found
    else if String.beq (String.slice s i 2) "::" then last_sep_index s (I64.add i 1) n i
    else last_sep_index s (I64.add i 1) n found

def str_mem (x : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons hd tl => if String.beq x hd then true else str_mem x tl,
    }

/// `a`'s elements followed by `b`'s. Deliberately this module's own rather than
/// the ambient `list_append`: `lang/module.mo` records that the two do not agree
/// on their binder (`lang/scope.mo`'s takes an explicit `{A : Type}`), and this
/// module has no stake in which one wins.
def strs_append (a b : List String) : List String :=
    match a {
        List.empty => b,
        List.cons hd tl => List.cons hd (strs_append tl b),
    }

def str_join (sep : String) (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons hd tl =>
            match tl {
                List.empty => hd,
                List.cons _ _ => String.concat hd (String.concat sep (str_join sep tl)),
            },
    }

def str_add_uniq (x : String) (xs : List String) : List String :=
    if str_mem x xs then xs else List.cons x xs

def str_union (a b : List String) : List String :=
    match a {
        List.empty => b,
        List.cons hd tl => str_add_uniq hd (str_union tl b),
    }

/// The key every name comparison in this module uses. The de Bruijn index a
/// `Term.var` also carries is deliberately ignored, matching the reference: it
/// compares the name half of a reference and nothing else, which
/// over-approximates "is this the def under check" and is therefore sound in
/// the direction that matters. `unnamed` never denotes a def, and `"_"` is
/// unreachable as a def name, so it is a safe key for one.
def debug_name_key (dbg : DebugName) : String :=
    match dbg {
        DebugName.named ident => strip_module_qualifier (show_identifier ident),
        DebugName.unnamed => "_",
    }

/// The pattern binders of a `match` case as keys, with `_` dropped -- a
/// wildcard proves nothing about the value it matched, so it is not a usable
/// witness that anything got smaller.
def id_keys (idents : List Identifier) : List String :=
    match idents {
        List.empty => List.empty,
        List.cons hd tl =>
            let k := show_identifier hd in
            if String.beq k "_" then id_keys tl else List.cons k (id_keys tl),
    }

// ------------------------------------------------------------ subterm env

/// `SubtermEnv`, to use the reference's own name for it: each formal parameter
/// mapped to the binders a `match` on that parameter (or on a known subterm of
/// it) has proved smaller than it. An association LIST rather than a map type,
/// because the entries are a handful of strings and a map would mean taking a
/// class-instance dependency purely to store them.
def env_lookup (param : String) (env : List (Pair String (List String))) : List String :=
    match env {
        List.empty => List.empty,
        List.cons hd tl =>
            match hd {
                Pair.pair k v => if String.beq k param then v else env_lookup param tl,
            },
    }

def env_add (param : String) (subs : List String) (env : List (Pair String (List String))) : List (Pair String (List String)) :=
    match env {
        List.empty => List.cons (Pair.pair param subs) List.empty,
        List.cons hd tl =>
            match hd {
                Pair.pair k v =>
                    if String.beq k param then List.cons (Pair.pair k (strs_append v subs)) tl
                    else List.cons (Pair.pair k v) (env_add param subs tl),
            },
    }

/// The one parameter `ident` is currently known to be a subterm of, if any.
/// This is what makes a `match` on an already-matched subterm extend the
/// ORIGINAL parameter's set rather than starting a new one.
def env_owner (ident : String) (env : List (Pair String (List String))) : Option String :=
    match env {
        List.empty => Option.none,
        List.cons hd tl =>
            match hd {
                Pair.pair k v => if str_mem ident v then Option.some k else env_owner ident tl,
            },
    }

// ------------------------------------------------------------------ terms

/// `t` with a `Term.ctx` position wrapper removed. Every step of every walk
/// below unwraps at most one `Ctx`, which is what the reference's walks do too
/// -- and it matters here more than there, because self-hosted wraps most terms
/// in one, so a `Ctx`-wrapped self-reference would otherwise read as neither an
/// identity (no decrease, keep looking) nor a subterm (a rejected call).
def strip_ctx (t : Term) : Term :=
    match t {
        Term.ctx _loc inner => strip_ctx inner,
        _ => t,
    }

/// An application chain's arguments, in SOURCE order: arguments are consed
/// outermost-first as the walk descends, and the outermost application holds
/// the last argument, so the list needs no reversing.
#[partial]
def app_args (t : Term) (acc : List Term) : List Term :=
    let inner := strip_ctx t in
    match inner {
        Term.app fun arg => app_args fun (List.cons arg acc),
        _ => acc,
    }

/// The head of an application chain -- the function something is being applied
/// to, which `as_recursive_call` tests for a recursive name.
#[partial]
def app_head (t : Term) : Term :=
    let inner := strip_ctx t in
    match inner {
        Term.app fun _arg => app_head fun,
        _ => inner,
    }

def term_is_recursive_ref (t : Term) (names : List String) : Bool :=
    match strip_ctx t {
        Term.var _idx dbg => str_mem (debug_name_key dbg) names,
        _ => false,
    }

/// A call to one of `names`, as its argument list, or `none` when `t` is not
/// such a call. A bare reference is deliberately NOT a call: the reference
/// implementation returns `None` for an empty argument list, and a self-
/// reference with nothing applied to it cannot decrease anything.
def as_recursive_call (t : Term) (names : List String) : Option (List Term) :=
    if term_is_recursive_ref (app_head t) names then
        let call_args := app_args t List.empty in
        if List.is_empty call_args then Option.none else Option.some call_args
    else Option.none

// ------------------------------------------------------------- parameters

/// A constrained def's term opens with the `__dict_<Class>` binders
/// `add_constraint_dict_params` prepends, and no call site passes them (see this
/// module's header). Dropping that leading run leaves exactly the declared
/// parameters, which is what the reference's implicit-skipping `extract_params`
/// produces. A def with no such binder -- the overwhelmingly common case -- is
/// returned unchanged.
def drop_leading_dict_params (params : List String) : List String :=
    match params {
        List.empty => List.empty,
        List.cons hd tl =>
            if String.starts_with "__dict_" hd then drop_leading_dict_params tl
            else params,
    }

/// The argument-side half of the same asymmetry, for the case where a leading
/// dictionary argument has already been inserted as a bare `__dict_*` variable.
def drop_leading_dict_args (args : List Term) : List Term :=
    match args {
        List.empty => List.empty,
        List.cons hd tl =>
            let is_dict := match strip_ctx hd {
                Term.var _idx dbg => String.starts_with "__dict_" (debug_name_key dbg),
                _ => false,
            } in
            if is_dict then drop_leading_dict_args tl else args,
    }

#[partial]
def collect_lam_params (t : Term) : List String :=
    match strip_ctx t {
        Term.lam dbg _typ inner => List.cons (debug_name_key (binder_name dbg)) (collect_lam_params inner),
        _ => List.empty,
    }

/// The formal parameters a def's body binds, outermost first, with any leading
/// implicit dictionary binder dropped. Only the LEADING `Term.lam` chain is
/// walked -- a lambda further inside the body binds nothing a call site can be
/// compared against.
def extract_params (t : Term) : List String :=
    drop_leading_dict_params (collect_lam_params t)

// -------------------------------------------------------------- the check

/// The reference's `is_identity`: this argument IS its parameter, so it says
/// nothing about decrease at this position -- not a failure, just no evidence.
def arg_is_self (arg : Term) (param : String) : Bool :=
    match strip_ctx arg {
        Term.var _idx dbg => String.beq (debug_name_key dbg) param,
        _ => false,
    }

/// The reference's `is_subterm`: this argument is a variable some `match` on
/// `param` (or on a known subterm of it) has proved strictly smaller.
def arg_is_subterm (env : List (Pair String (List String))) (param : String) (arg : Term) : Bool :=
    match strip_ctx arg {
        Term.var _idx dbg => str_mem (debug_name_key dbg) (env_lookup param env),
        _ => false,
    }

/// Whether this recursive call decreases, under the SIZE-CHANGE rule.
///
/// The rule is the lexicographic one the design section of
/// `plans/type-system/termination-checker.md` states, and until T1 the code did
/// not implement it: scan positions left to right, and require the FIRST
/// position whose argument is not the parameter ITSELF to be a strict subterm.
/// Earlier positions must therefore be UNCHANGED, and a decrease at a later
/// position cannot answer for an earlier one that grew.
///
/// The version before T1 recursed on the remaining positions when a position
/// was neither self nor a subterm, so `grow`
///
/// ```monad,ignore
/// pub def grow (a : Nat) (b : Nat) : Nat :=
///     match b {
///         Nat.zero => a,
///         Nat.succ b2 => grow (Nat.succ a) b2,   // a GROWS, b decreases
///     }
/// ```
///
/// was accepted: position 1 (`succ a`) was neither self nor a subterm, the scan
/// moved on, found `b2` at position 2, and answered `true`. MEASURED 2026-12-16
/// on a tree-built binary: `grow` is REJECTED now.
///
/// WHY THE RULE IS NOT WEAKENED FURTHER. Three softer forms were measured and
/// all three are unsound, which is worth recording so none is retried:
///
///   * "any position decreases" is the pre-T1 bug;
///   * "stop at the first non-self position" is the rule above (sound);
///   * "a decrease at or after the last growth settles the call" admits `grow`,
///     because `b2` IS a decrease and it comes after the growth of `a`;
///   * "skip an argument that mentions no parameter (a fresh accumulator) and
///     keep scanning" admits `grow`'s mirror image and is what the corpus's
///     accumulator folds need -- so those defs take a verified measure instead
///     (`#[terminating m]` on `BTreeMap.fold_go`'s tree parameter, whose every
///     recursive call does pass a subterm of it).
///
/// That last point is the honest division of labour: the structural rule stays
/// the simple, provable one, and the shapes it cannot state are the ones
/// `#[terminating <param>]` exists for (T2), with `#[partial]` as the last
/// resort. MEASURED: after T1 every violation it introduced in `init`, `std` and
/// `lang` was repaired that way, and `monad check init` is 0 errors with no
/// `#[terminating]` left in `init` at all.
def args_have_decrease (args : List Term) (params : List String) (env : List (Pair String (List String))) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            match params {
                List.empty => false,
                List.cons p prest =>
                    if arg_is_self a p then args_have_decrease rest prest env
                    else arg_is_subterm env p a,
            },
    }

/// A `match` makes each of its case binders a strict subterm of the scrutinee,
/// provided the scrutinee is a formal parameter or a known subterm of one --
/// directly if so, transitively (against the ORIGINAL parameter) if not. A
/// `match` on anything else, or a case whose binders are all `_`, extends
/// nothing.
def extend_env_from_match (env : List (Pair String (List String))) (scrutinee : Term) (cargs : List Identifier) (params : List String) : List (Pair String (List String)) :=
    match strip_ctx scrutinee {
        Term.var _idx dbg =>
            let sid := debug_name_key dbg in
            let news := id_keys cargs in
            if List.is_empty news then env
            else if str_mem sid params then env_add sid news env
            else match env_owner sid env {
                Option.some owner => env_add owner news env,
                Option.none => env,
            },
        _ => env,
    }

/// Each case of a `match` is checked against a FRESH copy of the outer
/// environment extended by that case's own binders: a binder in one arm says
/// nothing about another arm.
def check_cases (cases : List MatchCase) (key : String) (names : List String) (params : List String) (env : List (Pair String (List String))) (scrutinee : Term) : Option String :=
    match cases {
        List.empty => Option.none,
        List.cons c rest =>
            match c {
                MatchCase.mk _cname cargs cbody _fp _tn =>
                    match check_body cbody key names params (extend_env_from_match env scrutinee cargs params) {
                        Option.some msg => Option.some msg,
                        Option.none => check_cases rest key names params env scrutinee,
                    },
            },
    }

/// The reference's `check_body_termination`. On an application that IS a
/// recursive call the arguments are judged and the walk STOPS -- it does not
/// descend into the call's own subexpressions. That asymmetry is deliberate
/// there (the call is the thing under judgement, and a decrease found anywhere
/// inside it would be evidence about a different call) and is preserved here.
def check_body (body : Term) (key : String) (names : List String) (params : List String) (env : List (Pair String (List String))) : Option String :=
    match body {
        Term.lam _dbg _typ inner => check_body inner key names params env,
        Term.ctx _loc inner => check_body inner key names params env,
        Term.app fun arg =>
            match as_recursive_call body names {
                Option.some call_args =>
                    if args_have_decrease (drop_leading_dict_args call_args) params env then Option.none
                    else Option.some (args_not_structural_msg key body call_args params),
                Option.none =>
                    match check_body fun key names params env {
                        Option.some msg => Option.some msg,
                        Option.none => check_body arg key names params env,
                    },
            },
        Term.lit value =>
            match value {
                Literal.match_ scrutinee cases => check_cases cases key names params env scrutinee,
                Literal.if_ one two three =>
                    match check_body one key names params env {
                        Option.some msg => Option.some msg,
                        Option.none =>
                            match check_body two key names params env {
                                Option.some msg => Option.some msg,
                                Option.none => check_body three key names params env,
                            },
                    },
                _ => Option.none,
            },
        _ => Option.none,
    }

// ------------------------------------------------------------- call graph

def find_callees_cases (cases : List MatchCase) (names : List String) : List String :=
    match cases {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                MatchCase.mk _cname _cargs cbody _fp _tn => str_union (find_callees cbody names) (find_callees_cases rest names),
            },
    }

/// Every name in `names` that `t` references anywhere, deduplicated. This walk
/// is deliberately WIDER than `check_body`'s: the call graph only needs to know
/// who may call whom, so it descends into binders, into both sides of an
/// application, and into `Pi`/`Forall` types, where `check_body` does not.
def find_callees (t : Term) (names : List String) : List String :=
    match t {
        Term.var _idx dbg =>
            let k := debug_name_key dbg in
            if str_mem k names then List.cons k List.empty else List.empty,
        Term.app fun arg => str_union (find_callees fun names) (find_callees arg names),
        Term.lam _dbg _typ inner => find_callees inner names,
        Term.ctx _loc inner => find_callees inner names,
        // Merged; inert on the folded flavour -- a quantifier's domain is a
        // sort, and `find_callees` finds nothing in one.
        Term.pi _b arg ret => str_union (find_callees arg names) (find_callees ret names),
        Term.lit value =>
            match value {
                Literal.match_ scrutinee cases => str_union (find_callees scrutinee names) (find_callees_cases cases names),
                Literal.if_ one two three => str_union (find_callees one names) (str_union (find_callees two names) (find_callees three names)),
                _ => List.empty,
            },
        _ => List.empty,
    }

def graph_lookup (key : String) (graph : List (Pair String (List String))) : List String :=
    match graph {
        List.empty => List.empty,
        List.cons hd tl =>
            match hd {
                Pair.pair k v => if String.beq k key then v else graph_lookup key tl,
            },
    }

/// Every node reachable from `seeds` by following `graph`. `seen` doubles as the
/// visited set and the result, so a cycle terminates rather than recursing
/// forever -- which is the whole point of running this over a call graph.
#[partial]
def reach_acc (graph : List (Pair String (List String))) (work : List String) (seen : List String) : List String :=
    match work {
        List.empty => seen,
        List.cons hd tl =>
            if str_mem hd seen then reach_acc graph tl seen
            else reach_acc graph (strs_append (graph_lookup hd graph) tl) (List.cons hd seen),
    }

/// Every key's reachability set, computed once. `filter_mutual`'s candidate
/// test needs `reach(k)` for every `k` the start can reach, so asking for it
/// fresh per candidate made one `mutual_class` call cubic in the module --
/// and `check_defs` asked once per def, quartic. A parser-sized module paid
/// hours for a partition Tarjan finds in one pass; memoizing the walks keeps
/// the no-Tarjan shape below while collapsing it to one walk per key.
def reach_table (graph : List (Pair String (List String))) (keys : List String) : List (Pair String (List String)) :=
    match keys {
        List.empty => List.empty,
        List.cons k tl =>
            List.cons (Pair.pair k (reach_acc graph (graph_lookup k graph) List.empty))
                (reach_table graph tl),
    }

/// One entry of a reach (or class) table. Missing keys reach nothing, which
/// is what `graph_lookup` answers for them too.
def table_lookup (key : String) (tbl : List (Pair String (List String))) : List String :=
    match tbl {
        List.empty => List.empty,
        List.cons hd tl =>
            match hd {
                Pair.pair k v => if String.beq k key then v else table_lookup key tl,
            },
    }

def filter_mutual (tbl : List (Pair String (List String))) (start : String) (fwd : List String) (keys : List String) : List String :=
    match keys {
        List.empty => List.empty,
        List.cons k tl =>
            if String.beq k start then List.cons k (filter_mutual tbl start fwd tl)
            else if str_mem k fwd then
                if str_mem start (table_lookup k tbl)
                then List.cons k (filter_mutual tbl start fwd tl)
                else filter_mutual tbl start fwd tl
            else filter_mutual tbl start fwd tl,
    }

/// The defs that both reach and are reached by `start`, including `start`
/// itself. That is exactly the strongly connected component of `start`, so a
/// class of more than one member is a mutually recursive group -- and a class of
/// one means `start` is only self-recursive. This is where `find_mutual_groups`
/// lands without Tarjan: mutual reachability is an equivalence relation, so its
/// classes partition the graph the same way SCCs do, and no mutable
/// index/lowlink state has to be threaded through the walk. The reachability
/// sets come from `reach_table`'s memo rather than fresh walks.
def mutual_class (tbl : List (Pair String (List String))) (start : String) (keys : List String) : List String :=
    filter_mutual tbl start (table_lookup start tbl) keys

/// `cls`'s every member mapped to `cls`. Mutual classes are an equivalence
/// relation's classes, so one computation serves every member.
def assign_class (cls : List String) (members : List String) (acc : List (Pair String (List String))) : List (Pair String (List String)) :=
    match members {
        List.empty => acc,
        List.cons m tl => List.cons (Pair.pair m cls) (assign_class cls tl acc),
    }

/// The key -> class table every def looks its group up in. Each class is
/// computed for its first declaration-order member only; the members are
/// marked as assigned so later ones skip recomputing it.
def all_classes (tbl : List (Pair String (List String))) (keys : List String) (assigned : List String) (acc : List (Pair String (List String))) : List (Pair String (List String)) :=
    match keys {
        List.empty => acc,
        List.cons k tl =>
            if str_mem k assigned then all_classes tbl tl assigned acc
            else
                let cls : List String := mutual_class tbl k keys in
                all_classes tbl tl (strs_append cls assigned) (assign_class cls cls acc),
    }

def list_has_two (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons _hd tl =>
            match tl {
                List.empty => false,
                List.cons _ _ => true,
            },
    }

// ------------------------------------------------------------- the driver

def def_key (d : Def) : String :=
    match d {
        Def.mk {name, ..} => show_name_path name,
    }

def def_term (d : Def) : Term :=
    match d {
        Def.mk {term, ..} => term,
    }

/// The T2 measure: a def may name the parameter it claims shrinks, with
/// `#[terminating <param>]` or `#[decreasing <param>]`. This reads that name.
///
/// `attr_args` returns the args of the FIRST attribute of a name, so a def
/// carrying both is read from `decreasing` first (the older spelling). Only a
/// bare `AttrArg.ident` is a measure: `#[terminating "why"]` and
/// `#[terminating 64]` are rejected rather than silently ignored, because a
/// typo in the one place a proof is written is exactly the failure mode this
/// whole phase exists to remove.
///
/// `Option.none` means "no verified measure": either no argument was written
/// (the bare `#[terminating]` assertion, which T4 turns into an error at
/// `error` mode) or the argument is not an identifier.
pub type TerminationMeasure {
    /// No measure written: the exemption is an unverified assertion.
    unmeasured,
    /// A measure was written and names `param`.
    measured (param : String),
    /// An argument was written but is not a bare identifier.
    malformed (rendered : String),
}

pub def AttrArg.render (a : AttrArg) : String :=
    match a {
        AttrArg.ident id => show_identifier id,
        AttrArg.str s => String.concat "\"" (String.concat s "\""),
        AttrArg.num n => I64.to_string n,
        AttrArg.named k v => String.concat (show_identifier k) (String.concat " := " (AttrArg.render v)),
        AttrArg.group items => String.concat "[" (String.concat (str_join " " (List.map AttrArg.render items)) "]"),
    }

/// The measure a def declares, if any. `decreasing` is consulted first so a
/// def migrating from one spelling to the other is read by the older one until
/// it is deleted, matching `has_termination_exemption`'s order.
pub def termination_measure (attrs : List Attribute) : TerminationMeasure :=
    match attr_args (Identifier.id "decreasing") attrs {
        Option.some args => termination_measure_of_args args,
        Option.none => match attr_args (Identifier.id "terminating") attrs {
            Option.some args => termination_measure_of_args args,
            Option.none => TerminationMeasure.unmeasured,
        },
    }

pub def termination_measure_of_args (args : List AttrArg) : TerminationMeasure :=
    match args {
        List.empty => TerminationMeasure.unmeasured,
        List.cons a _rest => match a {
            AttrArg.ident id => TerminationMeasure.measured (show_identifier id),
            _ => TerminationMeasure.malformed (AttrArg.render a),
        },
    }

/// The message for a measure that names something the def does not declare as
/// a parameter. Deliberately lists the parameters: the remedy is a rename, and
/// the reader needs to see the spelling that would have worked.
def bad_measure_msg (key : String) (measure : String) (params : List String) : String :=
    String.concat "Termination measure '"
        (String.concat measure
            (String.concat "' of '" (String.concat key
                (String.concat "' names no parameter (declared: ("
                    (String.concat (str_join ", " params) "))")))))

/// The message for a measure that was verified against the def's parameters but
/// whose recursive calls do not shrink it. This is the diagnostic that makes
/// `#[terminating n]` a CLAIM the checker can refuse rather than an assertion
/// it has to believe.
def measure_not_decreasing_msg (key : String) (measure : String) (call : Term) : String :=
    String.concat "Termination measure '"
        (String.concat measure
            (String.concat "' of '" (String.concat key
                (String.concat "' is not passed a strict subterm of itself\n  Recursive call: "
                    (String.concat (show_term call)
                        (String.concat "\n  " (String.concat "at position "
                            (String.concat measure
                                " — every call must decrease it, or use #[partial]"))))))))

/// Is `measure` passed a strict subterm of itself at this call? The argument in
/// `measure`'s position must be a variable some `match` on `measure` (or on a
/// known subterm of it) proved smaller -- the same `arg_is_subterm` relation the
/// structural check uses, asked about ONE named position instead of "at least
/// one".
///
/// A call that passes the parameter itself is NOT a decrease: that is the case
/// `#[terminating n]` exists to make visible (`f n` recurses on `n`, so `n` is
/// not a measure of anything).
def call_decreases_measure (measure : String) (args : List Term) (params : List String)
    (env : List (Pair String (List String))) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            match params {
                List.empty => false,
                List.cons p prest =>
                    if String.beq p measure then arg_is_subterm env measure a
                    else call_decreases_measure measure rest prest env,
            },
    }

/// Every recursive call in `body` must shrink `measure`. Walks exactly like
/// `check_body`, so the same terms are judged, but reports the first OFFENDING
/// CALL rather than "some call did not decrease at any position".
def check_body_measure (body : Term) (key : String) (names : List String) (params : List String)
    (measure : String) (env : List (Pair String (List String))) : Option String :=
    match body {
        Term.lam _dbg _typ inner => check_body_measure inner key names params measure env,
        Term.ctx _loc inner => check_body_measure inner key names params measure env,
        Term.app fun arg =>
            match as_recursive_call body names {
                Option.some call_args =>
                    if call_decreases_measure measure (drop_leading_dict_args call_args) params env
                    then Option.none
                    else Option.some (measure_not_decreasing_msg key measure body),
                Option.none =>
                    match check_body_measure fun key names params measure env {
                        Option.some msg => Option.some msg,
                        Option.none => check_body_measure arg key names params measure env,
                    },
            },
        Term.lit value =>
            match value {
                Literal.match_ scrutinee cases =>
                    check_cases_measure cases key names params measure env scrutinee,
                Literal.if_ one two three =>
                    match check_body_measure one key names params measure env {
                        Option.some msg => Option.some msg,
                        Option.none =>
                            match check_body_measure two key names params measure env {
                                Option.some msg => Option.some msg,
                                Option.none => check_body_measure three key names params measure env,
                            },
                    },
                _ => Option.none,
            },
        _ => Option.none,
    }

def check_cases_measure (cases : List MatchCase) (key : String) (names : List String)
    (params : List String) (measure : String) (env : List (Pair String (List String)))
    (scrutinee : Term) : Option String :=
    match cases {
        List.empty => Option.none,
        List.cons c rest =>
            match c {
                MatchCase.mk _cname cargs cbody _fp _tn =>
                    match check_body_measure cbody key names params measure
                        (extend_env_from_match env scrutinee cargs params) {
                        Option.some msg => Option.some msg,
                        Option.none => check_cases_measure rest key names params measure env scrutinee,
                    },
            },
    }

def args_not_structural_msg (key : String) (call : Term) (args : List Term) (params : List String) : String :=
    let detail :=
        String.concat "Argument(s) ("
            (String.concat (str_join ", " (List.map show_term args))
                (String.concat ") are not structural subterms of parameter(s) ("
                    (String.concat (str_join ", " params) ")"))) in
    String.concat "Termination check failed for '"
        (String.concat key
            (String.concat "'\n  Recursive call: "
                (String.concat (show_term call)
                    (String.concat "\n  "
                        (String.concat detail " — add #[terminating] if this function is well-founded")))))

def no_params_msg (key : String) : String :=
    String.concat "No recursive parameters found for '" (String.concat key "'")

/// Whether `t` references `key` anywhere -- the call-graph question "is this
/// def recursive at all", not the judgement walk. Wider than `check_body` on
/// purpose: it descends into binders, into both sides of an application, and
/// into `Pi`/`Forall` domains, exactly as `find_callees` does, but for one
/// key and without building a set. A bare self-reference (nothing applied) is
/// deliberately a mention here, where `as_recursive_call` rejects it as a
/// call: a nullary def is a VALUE, so a self-reference in its body is the
/// cycle itself, and `check_one_def_mode`'s no-parameter arm judges it.
#[partial]
def body_mentions (t : Term) (key : String) : Bool :=
    match t {
        Term.var _idx dbg => String.beq (debug_name_key dbg) key,
        Term.app fun arg =>
            if body_mentions fun key then true else body_mentions arg key,
        Term.lam _dbg _typ inner => body_mentions inner key,
        Term.ctx _loc inner => body_mentions inner key,
        Term.pi _b arg ret =>
            if body_mentions arg key then true else body_mentions ret key,
        Term.lit value =>
            match value {
                Literal.match_ scrutinee cases =>
                    if body_mentions scrutinee key
                    then true
                    else body_mentions_cases cases key,
                Literal.if_ one two three =>
                    if body_mentions one key then true
                    else if body_mentions two key then true
                    else body_mentions three key,
                _ => false,
            },
        _ => false,
    }

#[partial]
def body_mentions_cases (cases : List MatchCase) (key : String) : Bool :=
    match cases {
        List.empty => false,
        List.cons c rest =>
            match c {
                MatchCase.mk { body := cbody, .. } =>
                    if body_mentions cbody key then true else body_mentions_cases rest key,
            },
    }

def def_callees (keys : List String) (d : Def) : Pair String (List String) :=
    Pair.pair (def_key d) (find_callees (def_term d) keys)

def collect_defs (decls : List Decl) : List Def :=
    match decls {
        List.empty => List.empty,
        List.cons d tl =>
            match d {
                Decl.def_d df => List.cons df (collect_defs tl),
                _ => collect_defs tl,
            },
    }

/// The check output's convention, applied here because these messages reach the
/// diagnostic list pre-rendered: `render_type_error`
/// (`lang/src/typecheck/diagnostic.mo`) opens every other diagnostic with
/// `error: `, and the host's own renderer prefixes uniformly, so a termination
/// error that skipped it would be the one diagnostic in the output not shaped
/// like the rest. A termination diagnostic carries no context name and no
/// location -- neither implementation has one to give -- so the prefix is the
/// whole of the rendering, and what follows it is the message body verbatim.
def render_diag (msg : String) : String :=
    String.concat "error: " msg

/// The diagnostic for a bare `#[terminating]` / `#[decreasing]` on a def the
/// structural rule could not justify: an exemption the checker has to BELIEVE.
/// Under `[termination] mode = "warn"` this is a warning; under the default
/// `error` mode it fails the build, which is what makes the migration
/// measurable instead of a claim.
///
/// It is never emitted for a def that passes the STRUCTURAL check: an attribute
/// on a structural def is merely stale, and the checker did not need it.
def unverified_exemption_msg (key : String) : String :=
    let hint := "hint: #[terminating <param>] must name a parameter that every call decreases, or #[partial]" in
    String.concat "Termination of '"
        (String.concat key
            (String.concat "' rests on an unverified assertion; " hint))

/// `check_def_measure`'s verdict, for a caller that must tell a WRONG measure
/// (an error in every mode) from an UNVERIFIED one (the migration debt `warn`
/// demotes). `error` is `none` when the def is accepted and the message
/// otherwise.
pub type MeasureVerdict {
    /// The def passes the structural check, or its measure is verified.
    accepted,
    /// A measure was written and does not hold. Wrong in every mode.
    wrong (message : String),
    /// No measure was written; the exemption is an assertion.
    unverified (message : String),
}

/// The same judgement as `check_def_measure`, as a verdict rather than a
/// diagnostic list, so `check_termination_all_mode` can classify it.
pub def measure_verdict (d : Def) (key : String) (params : List String) (names : List String)
    (structural_ok : Bool) : MeasureVerdict :=
    if structural_ok then MeasureVerdict.accepted
    else if has_attr (Identifier.id "partial") d.attrs then MeasureVerdict.accepted
    else match termination_measure d.attrs {
        TerminationMeasure.unmeasured => MeasureVerdict.unverified (unverified_exemption_msg key),
        TerminationMeasure.malformed rendered =>
            MeasureVerdict.wrong (String.concat "Termination measure of '" (String.concat key
                (String.concat "' is not a parameter name: " rendered))),
        TerminationMeasure.measured measure =>
            if str_mem measure params then
                match check_body_measure (def_term d) key names params measure List.empty {
                    Option.some msg => MeasureVerdict.wrong msg,
                    Option.none => MeasureVerdict.accepted,
                }
            else MeasureVerdict.wrong (bad_measure_msg key measure params),
    }

/// `check_termination_all`'s classified sibling: the same check, with the
/// mote's `[termination] mode` deciding which channel each verdict lands in.
///
/// `mode` demotes EXACTLY the `unverified` verdict. A `wrong` measure fails in
/// both modes -- it is a false claim, not a debt -- and the structural failures
/// (a call that does not decrease, a nullary cycle) always fail.
pub def check_termination_all_mode (mode : TerminationMode) (decls : List Decl) : CheckTermination :=
    let defs := collect_defs decls in
    let keys := List.map def_key defs in
    let graph := List.map (def_callees keys) defs in
    let tbl := reach_table graph keys in
    let classes := all_classes tbl keys List.empty List.empty in
    check_defs_mode mode defs classes

/// Every def's diagnostics, split by channel. A def in a mutual group is judged
/// against the whole group, exactly as `check_defs` does.
pub def check_defs_mode (mode : TerminationMode) (defs : List Def)
    (classes : List (Pair String (List String))) : CheckTermination :=
    match defs {
        List.empty =>
            let empty : CheckTermination := { errors := List.empty, warnings := List.empty } in
            empty,
        List.cons d tl =>
            let key := def_key d in
            let group := table_lookup key classes in
            let grouped := list_has_two group in
            let names := if grouped then group else List.cons key List.empty in
            let here := check_one_def_mode mode d names grouped in
            let there := check_defs_mode mode tl classes in
            let both : CheckTermination := {
                errors := strs_append here.errors there.errors,
                warnings := strs_append here.warnings there.warnings,
            } in
            both,
    }

pub def check_one_def_mode (mode : TerminationMode) (d : Def) (names : List String)
    (in_group : Bool) : CheckTermination :=
    let key := def_key d in
    let params := extract_params (def_term d) in
    let structural_ok :=
        match check_body (def_term d) key names params List.empty {
            Option.some _ => false,
            Option.none => true,
        } in
    if List.is_empty params then
        // The `#[partial]` exemption applies HERE too, and this arm must ask
        // before the cycle test: a nullary def that is part of a genuine
        // mutual-recursion cycle is exactly the parser-table idiom
        // (`lang/src/parser.mo`'s `decl_parsers`/`atom_parsers` are nullary
        // list-valued thunks whose alternatives reach back through the whole
        // grammar), and every such site already says `#[partial]`. The
        // measure ladder below consults the attribute inside
        // `measure_verdict`, but this arm returns before it, so without this
        // check the exemption was silently unavailable to parameterless defs
        // -- `monad check lang` reported `No recursive parameters found for
        // 'decl_parsers'` while the Rust host, which tests the exemption
        // first (`check_termination`), accepted it.
        //
        // It stays a narrow exemption: the attribute is a written claim on
        // the def, not a mode, and a nullary def WITHOUT it is still judged
        // by the cycle test below.
        if has_attr (Identifier.id "partial") d.attrs then
            let fine : CheckTermination := { errors := List.empty, warnings := List.empty } in
            fine
        else
            let cycle := in_group || body_mentions (def_term d) key in
            if cycle then
                let bad : CheckTermination := {
                    errors := List.cons (render_diag (no_params_msg key)) List.empty,
                    warnings := List.empty,
                } in
                bad
            else
                let fine : CheckTermination := { errors := List.empty, warnings := List.empty } in
                fine
    else match measure_verdict d key params names structural_ok {
        MeasureVerdict.accepted =>
            let fine : CheckTermination := { errors := List.empty, warnings := List.empty } in
            fine,
        MeasureVerdict.wrong msg =>
            let bad : CheckTermination := {
                errors := List.cons (render_diag msg) List.empty,
                warnings := List.empty,
            } in
            bad,
        MeasureVerdict.unverified msg => match mode {
            TerminationMode.termination_error =>
                let bad : CheckTermination := {
                    errors := List.cons (render_diag msg) List.empty,
                    warnings := List.empty,
                } in
                bad,
            TerminationMode.termination_warn =>
                let debt : CheckTermination := {
                    errors := List.empty,
                    warnings := List.cons (render_diag msg) List.empty,
                } in
                debt,
        },
    }

/// A module's termination diagnostics, split by the channel its mote's
/// `[termination] mode` puts them in. The struct exists so a `warn` mote can
/// keep building while its unverified assertions are still COUNTED -- a check
/// that silently dropped them would make the migration unmeasurable.
pub struct CheckTermination {
    errors : List String,
    warnings : List String,
}

/// Termination-check a module's own `def`s, returning one diagnostic per failing
/// def. This is the entry point `check_module_with_scope` (`lang/src/module.mo`)
/// calls, which is where the host calls its own `check_termination_all`
/// (`rust/core/src/core_check_module.rs`): once, per checked module, over that
/// module's own top-level defs.
pub def check_termination_all (decls : List Decl) : List String :=
    let res := check_termination_all_mode TerminationMode.termination_error decls in
    strs_append res.errors res.warnings

// ------------------------------------------------------------------ tests
//
// The checker's input is a `Term`, so these build terms directly -- the same
// thing the reference implementation's own unit tests do, and the only way to
// reach shapes the corpus does not contain: a bare self-call, a mutual group
// none of whose members decrease, a leading dictionary binder. They run under
// both runners, so a change to the walk has to keep satisfying them there.

def t_var (s : String) : Term := Term.var (0 - 1) (DebugName.named (Identifier.id s))

def t_lam (s : String) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id s)) Term.hole body

def t_app (f : Term) (a : Term) : Term := Term.app f a

def t_case (name : String) (binders : List String) (body : Term) : MatchCase :=
    MatchCase.mk (Identifier.id name) (List.map Identifier.id binders) body Option.none Option.none

def t_match (scrutinee : Term) (cases : List MatchCase) : Term :=
    Term.lit (Literal.match_ scrutinee cases)

/// A top-level `def` decl carrying `term`. The declared type is a hole -- this
/// module reads only a def's `name`, `term` and `attrs`, and the checker never
/// looks at the type at all.
def t_def (name : String) (term : Term) (attrs : List Attribute) : Decl :=
    Decl.def_d (Def.mk (NamePath.mk (List.cons (Identifier.id name) List.empty))
        Term.hole term List.empty attrs Visibility.package_private List.empty)

def t_partial_attr : Attribute := Attribute.mk (Identifier.id "partial") List.empty

/// `#[decreasing n]` -- the argument-carrying exemption. Written with a real
/// `AttrArg` rather than an empty list because the argument is the whole point
/// of the attribute, and because reading it back is what `attr_args` (over
/// `has_attr`) exists for.
def t_decreasing_attr : Attribute :=
    Attribute.mk (Identifier.id "decreasing")
        (List.cons (AttrArg.ident (Identifier.id "n")) List.empty)

#[test]
#[test]
def test_termination_accepts_recursion_on_a_matched_subterm : Bool :=
    let cases := List.cons
        (t_case "nil" List.empty Term.hole)
        (List.cons
            (t_case "cons" (List.cons "head" (List.cons "tail" List.empty))
                (t_app (t_var "len") (t_var "tail")))
            List.empty) in
    let d := t_def "len" (t_lam "xs" (t_match (t_var "xs") cases)) List.empty in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// **THE T1 PIN.** A call that decreases at a LATER position while an EARLIER
/// one grows is a divergent program, and must be rejected. This is `grow` from
/// the plan:
///
/// ```monad,ignore
/// pub def grow (a : Nat) (b : Nat) : Nat :=
///     match b { Nat.zero => a, Nat.succ b2 => grow (Nat.succ a) b2 }
/// ```
///
/// built as a term: the recursive call passes `succ a` where `a` is expected
/// and the matched binder `b2` where `b` is. The old `args_have_decrease`
/// accepted it -- position 1 is not self, not a subterm, so it recursed on
/// position 2, found `b2`, and answered `true` -- which made the whole check a
/// heuristic. The reference implementation (`rust/core/src/eval/termination.rs`)
/// has the same rule and the same fix; both are pinned here and there.
///
/// `succ a` is written as a CONSTRUCTOR APPLICATION so the case is the growing
/// argument and not merely a non-self variable.
#[test]
def test_termination_rejects_a_call_that_grows_an_earlier_argument : Bool :=
    let cases := List.cons
        (t_case "z" List.empty Term.hole)
        (List.cons
            (t_case "s" (List.cons "b2" List.empty)
                (t_app (t_app (t_var "grow") (t_app (t_var "succ") (t_var "a"))) (t_var "b2")))
            List.empty) in
    let d := t_def "grow" (t_lam "a" (t_lam "b" (t_match (t_var "b") cases))) List.empty in
    // The message is checked WITHOUT its `error: ` prefix: `check_termination_all`
    // renders through `render_diag`, which adds it, and this pin is about the
    // JUDGEMENT rather than the rendering (the prefix has its own pin above).
    // Both channels: `check_termination_all` renders through `render_diag`,
    // which adds the `error: ` prefix, and this pin is about the JUDGEMENT
    // rather than the rendering (the prefix has its own pin). `strs_append` of
    // the two channels is what the unclassified entry point returns.
    let res := check_termination_all_mode TerminationMode.termination_error (List.cons d List.empty) in
    let msgs : List String := strs_append res.errors res.warnings in
    match msgs {
        List.cons msg _ => String.contains msg "grow",
        List.empty => false,
    }

/// The negative control for the pin above, and the shape the size-change rule
/// must NOT break: the argument at an earlier position is the parameter
/// ITSELF, so it carries no information and the later position is free to
/// supply the decrease. Without this arm of the rule, every multi-argument
/// structural recursion in the corpus (`Nat.sub a b`, `List.append` in its
/// accumulator forms, `big_add_go a b carry acc`) would be rejected.
#[test]
def test_termination_accepts_a_decrease_at_a_later_position : Bool :=
    let cases := List.cons
        (t_case "z" List.empty Term.hole)
        (List.cons
            (t_case "s" (List.cons "m2" List.empty)
                (t_app (t_app (t_var "f") (t_var "n")) (t_var "m2")))
            List.empty) in
    let d := t_def "f" (t_lam "n" (t_lam "m" (t_match (t_var "m") cases))) List.empty in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// The transitive case: the call is on a binder of a match on a binder of the
/// outer match, which is a subterm of the same original parameter.
#[test]
def test_termination_accepts_a_transitively_matched_subterm : Bool :=
    let inner := List.cons
        (t_case "nil" List.empty Term.hole)
        (List.cons
            (t_case "cons" (List.cons "b" (List.cons "more" List.empty))
                (t_app (t_var "f") (t_var "more")))
            List.empty) in
    let outer := List.cons
        (t_case "nil" List.empty Term.hole)
        (List.cons
            (t_case "cons" (List.cons "a" (List.cons "rest" List.empty))
                (t_match (t_var "rest") inner))
            List.empty) in
    let d := t_def "f" (t_lam "xs" (t_match (t_var "xs") outer)) List.empty in
    List.is_empty (check_termination_all (List.cons d List.empty))

#[test]
def test_termination_skips_a_def_marked_partial : Bool :=
    let d := t_def "loop" (t_lam "n" (t_app (t_var "loop") (t_var "n")))
        (List.cons t_partial_attr List.empty) in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// `#[partial]` must reach the NO-PARAMETER arm, which returns before the
/// measure ladder that otherwise consults it. The shape is real, not
/// invented: `lang/src/parser.mo`'s `decl_parsers`/`atom_parsers` are nullary
/// list-valued thunks whose alternatives reach back through the whole
/// grammar, so they sit in a genuine mutual cycle with no parameters to
/// measure -- the parser-table idiom, exempted by the attribute.
///
/// This went unnoticed because every OTHER `#[partial]` site a check happened
/// to reach had parameters; `monad check lang` found it
/// (`No recursive parameters found for 'decl_parsers'`) while the Rust host,
/// which tests the exemption before the nullary arm, accepted the same def.
#[test]
def test_termination_partial_exempts_a_nullary_cycle : Bool :=
    let d := t_def "decl_parsers" (t_var "decl_parsers") (List.cons t_partial_attr List.empty) in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// The negative control for the pin above: the SAME nullary cycle with no
/// `#[partial]` is still rejected, so the fix widened the exemption to a
/// written claim and not to parameterless defs in general.
#[test]
def test_termination_rejects_an_unmarked_nullary_cycle : Bool :=
    let d := t_def "decl_parsers" (t_var "decl_parsers") List.empty in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "No recursive parameters found for 'decl_parsers'",
        List.empty => false,
    }

/// Each member of a group is reported, not just the first: the group as a whole
/// fails, and which of its members was written first is not a meaningful thing
/// to be told. Counted with the checker's own `list_has_two` rather than a
/// nested pattern -- patterns go one constructor level deep.
#[test]
def test_termination_reports_every_member_of_a_mutual_group : Bool :=
    let even := t_def "is_even" (t_lam "n" (t_app (t_var "is_odd") (t_var "n"))) List.empty in
    let odd := t_def "is_odd" (t_lam "n" (t_app (t_var "is_even") (t_var "n"))) List.empty in
    list_has_two (check_termination_all (List.cons even (List.cons odd List.empty)))

/// The soundness pin: a def with no parameters whose body references itself
/// is a value-position cycle -- `#[proof] def boom : Void := boom` is the
/// attack, and `Void` is the prelude's empty type, so accepting it
/// inhabits `False` and makes every proof in the language vacuous. This
/// used to check clean (the standalone no-parameter arm returned nothing
/// without even walking the body); the reference implementation gained the
/// same recursion-conditional rule, so both checkers now reject it.
#[test]
def test_termination_rejects_a_lone_nullary_self_reference : Bool :=
    let d := t_def "boom" (t_var "boom") List.empty in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "No recursive parameters found for 'boom'",
        List.empty => false,
    }

/// The negative control for the pin above: the many legitimate nullary defs
/// (constants, nullary `#[native]` wrappers) mention nothing and stay
/// accepted. The body here is a var OTHER than the def's own key, so the
/// mention walk is the only thing that can tell this case from the one
/// above -- a fix that rejected every parameterless def would fail it.
#[test]
def test_termination_accepts_a_lone_def_without_parameters : Bool :=
    let d := t_def "g" (t_var "x") List.empty in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// A nullary self-reference hidden inside a match arm must not escape:
/// `body_mentions` is a wider walk than the judgement walk, so the
/// reference cannot hide in a case body.
#[test]
def test_termination_rejects_a_nullary_self_reference_in_a_match_arm : Bool := let cases := List.cons
    (t_case "true" List.empty (t_var "absurd"))
    (List.cons (t_case "false" List.empty Term.hole) List.empty) in
    let d := t_def "absurd" (t_match (t_var "b") cases) List.empty in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "No recursive parameters found for 'absurd'",
        List.empty => false,
    }

/// `add_constraint_dict_params` prepends an implicit `__dict_<Class>` binder to
/// a constrained def's term, and no call site passes one. Without the leading
/// strip the parameters would be off by one against the arguments and this
/// would be rejected -- so the test is discriminating, not decorative.
#[test]
def test_termination_ignores_a_leading_dictionary_parameter : Bool :=
    let cases := List.cons
        (t_case "z" List.empty Term.hole)
        (List.cons
            (t_case "s" (List.cons "m" List.empty) (t_app (t_var "f") (t_var "m")))
            List.empty) in
    let term := t_lam "__dict_Show" (t_lam "n" (t_match (t_var "n") cases)) in
    let d := t_def "f" term List.empty in
    List.is_empty (check_termination_all (List.cons d List.empty))

// ─── T2: the measure is VERIFIED, not asserted ────────────────────────
//
// Before T2 the three exemption attributes were all assertions: writing one
// was a claim the checker had to believe. These pins are what make
// `#[terminating n]` a checkable CLAIM -- a wrong measure is refused, and the
// refusal names the position.

/// A measure naming something that is not a parameter. The remedy is a rename,
/// so the message lists the declared parameters.
#[test]
def test_termination_rejects_a_measure_that_is_not_a_parameter : Bool :=
    let d := t_def "f" (t_lam "n" (t_app (t_var "f") (t_var "n")))
        (List.cons (Attribute.mk (Identifier.id "terminating")
            (List.cons (AttrArg.ident (Identifier.id "m")) List.empty)) List.empty) in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "names no parameter",
        List.empty => false,
    }

/// A measure that IS a parameter, but whose recursive call passes it
/// UNCHANGED. This is the assertion the old code believed: `f n` recurses on
/// `n` forever. T2 refused it, so `#[terminating n]` on this def is a lie the
/// checker can now see.
#[test]
def test_termination_rejects_a_measure_the_call_does_not_decrease : Bool :=
    let d := t_def "f" (t_lam "n" (t_app (t_var "f") (t_var "n")))
        (List.cons (Attribute.mk (Identifier.id "terminating")
            (List.cons (AttrArg.ident (Identifier.id "n")) List.empty)) List.empty) in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "is not passed a strict subterm of itself",
        List.empty => false,
    }

/// The acceptance twin: the same def, the same measure, but the call descends
/// into a matched subterm. A rule that rejected every measured def would pass
/// the two pins above and fail this one.
#[test]
def test_termination_accepts_a_measure_the_call_decreases : Bool :=
    let cases := List.cons
        (t_case "z" List.empty Term.hole)
        (List.cons
            (t_case "s" (List.cons "m" List.empty) (t_app (t_var "f") (t_var "m")))
            List.empty) in
    let d := t_def "f" (t_lam "n" (t_match (t_var "n") cases))
        (List.cons (Attribute.mk (Identifier.id "terminating")
            (List.cons (AttrArg.ident (Identifier.id "n")) List.empty)) List.empty) in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// A structural def needs NO measure: its recursion is already proved, so a
/// written measure is not consulted at all. This is what keeps T2 from
/// rejecting the corpus's 500-odd `#[terminating]` defs, most of which are
/// structural and whose attribute is merely stale.
#[test]
def test_termination_ignores_a_measure_when_the_call_is_structural : Bool :=
    let cases := List.cons
        (t_case "z" List.empty Term.hole)
        (List.cons
            (t_case "s" (List.cons "m" List.empty) (t_app (t_var "f") (t_var "m")))
            List.empty) in
    let d := t_def "f" (t_lam "n" (t_match (t_var "n") cases))
        (List.cons (Attribute.mk (Identifier.id "terminating")
            (List.cons (AttrArg.ident (Identifier.id "not_a_param")) List.empty)) List.empty) in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// `#[partial]` survives T2 unchanged: it is the one arm that needs no
/// justification, and it is where a def whose measure is not statable (a
/// `String` being shortened, an `I64` counting down) must go.
#[test]
def test_termination_still_honours_partial_for_a_non_structural_def : Bool :=
    let d := t_def "spin" (t_lam "n" (t_app (t_var "spin") (t_var "n")))
        (List.cons t_partial_attr List.empty) in
    List.is_empty (check_termination_all (List.cons d List.empty))

/// `#[decreasing n]` is T2's older spelling and is verified identically: a
/// measure that does not hold is refused there too, so a def cannot dodge the
/// check by choosing the deprecated attribute.
#[test]
def test_termination_verifies_a_decreasing_measure_too : Bool :=
    let d := t_def "f" (t_lam "n" (t_app (t_var "f") (t_var "n")))
        (List.cons t_decreasing_attr List.empty) in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "is not passed a strict subterm of itself",
        List.empty => false,
    }

/// A non-identifier argument is refused rather than silently read as "no
/// measure": `#[terminating "because"]` is a typo in the one place a proof is
/// written, and accepting it would make the attribute unverifiable in practice.
#[test]
def test_termination_rejects_a_non_identifier_measure : Bool :=
    let d := t_def "f" (t_lam "n" (t_app (t_var "f") (t_var "n")))
        (List.cons (Attribute.mk (Identifier.id "terminating")
            (List.cons (AttrArg.str "because") List.empty)) List.empty) in
    match check_termination_all (List.cons d List.empty) {
        List.cons msg _ => String.contains msg "is not a parameter name",
        List.empty => false,
    }
