/// Static dictionary projection -- allocation-free primitives plan, M2
/// (plans/implementations/2026-12-26-inline-primitives-and-static-dispatch.md,
/// option B), prototyped behind a flag.
///
/// `a + b` on F64 elaborates to `HAdd_A_A_A_add __Dict_Add_F64 a b`: per
/// evaluation the dictionary is constructed (alloc_closure +
/// alloc_constructor) and applied indirectly. This pass rewrites such an
/// application to the direct call its projection yields (`F64.add a b`),
/// which the emitter already compiles as one direct call.
///
/// The fold reuses the kernel reducer (`lib::kernel::mono`) against a table
/// restricted to the dispatch vocabulary -- promoted class-method,
/// instance-method and `__Dict_*` defs, whose symbols start uppercase after
/// the module qualifier -- so user defs referenced from an application's
/// arguments stay rigid and are never inlined (the plan's non-goal: no
/// general specialization). Three guards keep the fold safe and total:
///
/// * Only FULL applications fire (the spine must carry the head def's
///   leading-lam arity): a partial prefix folds to an unapplied method
///   lambda that no longer names a dispatch head, which then blocks the
///   full call's own fold -- measured redexes in the emitted IR.
/// * Recursive defs are pruned from the table: a def whose body reaches
///   itself through table references sends the reducer's delta chase into
///   unbounded recursion (the head-loop fuel does not bound the
///   children-reduction path) -- measured SIGSEGV on `Clone.clone` of a
///   `List String`, whose instance method and dictionary reference each
///   other.
/// * A candidate is accepted only when the folded term no longer
///   references any `__Dict_*` def and has no lambda on top or in
///   operator position at its head; anything else keeps the original
///   term exactly, so parametric dispatch is untouched.
///
/// Gated on MONAD_STATIC_DISPATCH=1 (default off: byte-identical IR when
/// unset -- verified against the flag-off baseline).
use lang::checked {Checked.Decl, Checked.Def}
use lang::name_text {unqualify_def_name}
use lang::pretty {show_term}
use lang::typecheck::traverse {term_map_children}
use lang::types {DebugName, Minor, Term, term_peel}
use lib::decls {def_body_term, def_name_str, extract_defs}
use lib::free_names {collect_referenced_names}
use lib::kernel::mono {
    binder_text, head_name_of, has_no_body, id_text, reduce_with, spine_args_of, spine_head_of,
}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::list {List.any}
use std::map {HashMap}
open IO {get_env}

/// The dispatch vocabulary: `__Dict_*` outright, or a symbol whose
/// unqualified segment starts uppercase, carries `_` and has no `.`
/// (`HAdd_A_A_A_add`, `Add_F64_add`, `Monad_IO_bind`). Source defs are
/// lowercase or `Type.method` (a dot), so they never enter the table.
def is_dispatch_symbol (s : String) : Bool :=
    if String.contains s "__Dict_"
    then true
    else
        let seg := unqualify_def_name s in
        if String.contains seg "."
        then false
        else if Bool.not (String.contains seg "_")
        then false
        else starts_upper seg

def starts_upper (s : String) : Bool :=
    String.contains "ABCDEFGHIJKLMNOPQRSTUVWXYZ" (String.slice s 0 1)

/// The reduction table: defs in the dispatch vocabulary, natives excluded
/// (unfolding one replaces the call with its hole -- mono.mo's Phase 2
/// bug 4), and RECURSIVE defs excluded: a def whose body reaches itself
/// through table references would send the reducer's delta chase into
/// unbounded recursion -- the head-loop fuel does not bound the
/// children-reduction path, which re-enters reduce_with with fresh fuel
/// (measured: SIGSEGV folding `Clone.clone` on a `List String` -- the
/// `Clone (List A)` instance's promoted method and its dictionary
/// reference each other). Calls to recursive defs keep their dictionaries.
/// Built like `build_def_table`, filtered.
def dispatch_table (decl_list : List Checked.Decl) : HashMap String Term :=
    let entries := dispatch_entries (extract_defs decl_list) List.empty in
    let full := insert_entries entries str_map_empty in
    prune_recursive entries full str_map_empty

/// (name, body) pairs for dispatch-vocabulary defs that have bodies.
def dispatch_entries (defs : List Checked.Def) (acc : List (Pair String Term)) : List (Pair String Term) := match defs {
    List.empty => acc,
    List.cons d rest =>
        let name := def_name_str d in
        if has_no_body d
        then dispatch_entries rest acc
        else if is_dispatch_symbol name
        then dispatch_entries rest (List.cons (Pair.pair name (def_body_term d)) acc)
        else dispatch_entries rest acc,
}

def insert_entries (entries : List (Pair String Term)) (acc : HashMap String Term) : HashMap String Term := match entries {
    List.empty => acc,
    List.cons e rest =>
        match e {
            Pair.pair name body => insert_entries rest (str_map_insert name body acc),
        },
}

def prune_recursive (entries : List (Pair String Term)) (full : HashMap String Term) (acc : HashMap String Term) : HashMap String Term := match entries {
    List.empty => acc,
    List.cons e rest =>
        match e {
            Pair.pair name body =>
                if reaches_self full name
                then prune_recursive rest full acc
                else prune_recursive rest full (str_map_insert name body acc),
        },
}

/// Can `start` reach itself through one or more table references?
#[partial]
def reaches_self (full : HashMap String Term) (start : String) : Bool :=
    reaches_from full start start List.empty

#[partial]
def reaches_from (full : HashMap String Term) (current : String) (target : String) (visited : List String) : Bool :=
    if list_member visited current
    then false
    else match str_map_lookup current full {
        Option.none => false,
        Option.some body =>
            let refs := table_refs full (collect_referenced_names body List.empty) List.empty in
            refs_reach full refs target (List.cons current visited),
    }

#[partial]
def refs_reach (full : HashMap String Term) (refs : List String) (target : String) (visited : List String) : Bool := match refs {
    List.empty => false,
    List.cons r rest =>
        if String.beq r target
        then true
        else if reaches_from full r target visited
        then true
        else refs_reach full rest target visited,
}

/// The referenced names that are themselves table keys.
def table_refs (full : HashMap String Term) (names : List String) (acc : List String) : List String := match names {
    List.empty => acc,
    List.cons n rest =>
        match str_map_lookup n full {
            Option.some _body => table_refs full rest (List.cons n acc),
            Option.none => table_refs full rest acc,
        },
}

def list_member (xs : List String) (x : String) : Bool := match xs {
    List.empty => false,
    List.cons h rest => if String.beq h x then true else list_member rest x,
}

/// The name of a global reference (negative -- sentinel -- var index with a
/// named DebugName), or "" for anything else. `Term.app` layers are peeled
/// recursively: a nullary def reference may sit wrapped in its unit
/// application.
#[partial]
def global_ref_name (t : Term) : String := match term_peel t {
    Term.var idx dbg =>
        if I64.lt idx 0
        then match dbg {
            DebugName.named id => id_text id,
            DebugName.unnamed => "",
        }
        else "",
    Term.app f _a => global_ref_name f,
    _ => "",
}

def term_has_dict_ref (t : Term) : Bool :=
    List.any (fn n => String.contains n "__Dict_") (collect_referenced_names t List.empty)

/// reduce_with to a fixpoint (bounded): one pass can leave beta redexes in
/// positions its own loop does not re-examine; further passes over the result
/// catch them. Stops when the rendering stops changing.
def reduce_fixpoint (defs : HashMap String Term) (t : Term) : Term :=
    let once := reduce_with defs t in
    let twice := reduce_with defs once in
    if String.beq (dump_term once) (dump_term twice)
    then twice
    else reduce_with defs twice

/// The call arity of a dispatch def: its number of leading parameter lams,
/// chasing var-ref aliases (`def A := B` calls with B's arity). Option.none
/// when the name is not in the table or the chase exceeds its bound -- such
/// a head is not fired on.
def call_arity (restricted : HashMap String Term) (name : String) : Option I64 :=
    call_arity_go restricted name 32

#[partial]
def call_arity_go (restricted : HashMap String Term) (name : String) (bound : I64) : Option I64 :=
    if I64.lt bound 1
    then Option.none
    else match str_map_lookup name restricted {
        Option.none => Option.none,
        Option.some body => leading_lam_count restricted body bound,
    }

#[partial]
def leading_lam_count (restricted : HashMap String Term) (t : Term) (bound : I64) : Option I64 :=
    if I64.lt bound 1
    then Option.none
    else match term_peel t {
        Term.lam _b _typ body =>
            match leading_lam_count restricted body (bound - 1) {
                Option.none => Option.none,
                Option.some n => Option.some (n + 1),
            },
        Term.var idx dbg =>
            if I64.lt idx 0
            then match dbg {
                DebugName.named id => call_arity_go restricted (id_text id) (bound - 1),
                DebugName.unnamed => Option.some 0,
            }
            else Option.some 0,
        _ => Option.some 0,
    }

/// An incomplete fold leaves a lambda on top of the result or in operator
/// position at its head: a partial-application prefix that consumed its
/// dictionary but left the method unapplied. Deeper positions are not
/// walked -- the reducer betas every app child it reaches, and the fold
/// never writes into con fields, so a surviving redex can only sit at the
/// top. Such a result keeps the original term.
def lam_operator_result (t : Term) : Bool := match term_peel t {
    Term.lam _b _typ _body => true,
    Term.app _f _a => match term_peel (spine_head_of t) {
        Term.lam _b _typ _body => true,
        _ => false,
    },
    _ => false,
}

/// One candidate application: spine head is a dispatch-vocabulary global
/// ref and the first argument is a `__Dict_*` global ref (dictionaries are
/// passed first). Fires only on a FULL application -- the spine must carry
/// at least the head def's leading-lam arity -- because a partial prefix
/// (`HAdd dict`, `HAdd dict x`) folds to an unapplied method lambda that no
/// longer names a dispatch head, which then blocks the full call's own fold
/// (measured: the walk left `(fn a => fn b => F64.mul a b) 1.5 2.0` redexes
/// in the emitted IR exactly this way). The reducer deltas the dictionary
/// reference itself -- its scrutinee reduction is what makes the kernel's
/// chain fold fire -- so the node goes in whole. Accepted only when no
/// `__Dict_*` reference survives and no lambda is left on top or at the
/// head of the result.
def fold_candidate (restricted : HashMap String Term) (t : Term) : Term := match t {
    Term.ctx loc inner => Term.ctx loc (fold_candidate restricted inner),
    Term.app _f _a =>
        let hd := spine_head_of t in
        let args := spine_args_of t in
        match args {
            List.cons arg0 _rest =>
                let dname := global_ref_name arg0 in
                if Bool.not (String.contains dname "__Dict_")
                then t
                else
                    let hname := head_name_of hd in
                    if Bool.not (is_dispatch_symbol hname)
                    then t
                    else match call_arity restricted hname {
                        Option.none => t,
                        Option.some arity =>
                            if I64.lt arity 1
                            then t
                            else if I64.lt (List.length args) arity
                            then t
                            else
                                let folded := reduce_fixpoint restricted t in
                                if term_has_dict_ref folded
                                then t
                                else if lam_operator_result folded
                                then t
                                else folded,
                    },
            List.empty => t,
        },
    _ => t,
}

/// Bottom-up: children fold first, then the node itself, so a nested chain
/// (`(x * y) + z`) is folded inside-out.
#[partial]
def fold_term (restricted : HashMap String Term) (t : Term) : Term :=
    fold_candidate restricted (term_map_children (fold_term restricted) t)

def fold_decl (restricted : HashMap String Term) (d : Checked.Decl) : Checked.Decl := match d {
    Checked.Decl.def_cd def_ => match def_ {
        Checked.Def.mk { name, typ, term, constraints, attrs, vis, params } =>
            Checked.Decl.def_cd (Checked.Def.mk name typ (fold_term restricted term) constraints attrs vis params),
    },
    _ => d,
}

def fold_decls (decl_list : List Checked.Decl) : List Checked.Decl :=
    List.map (fold_decl (dispatch_table decl_list)) decl_list

/// Full term rendering for the fixpoint comparison in `reduce_fixpoint` --
/// `show_term` renders an elim as just its scrutinee, which hides exactly
/// the minors this pass rewrites, so two different terms could compare
/// equal and stop the loop early.
#[partial]
def dump_term (t : Term) : String := match term_peel t {
    Term.var idx dbg => match dbg {
        DebugName.named id => String.concat (id_text id) (String.concat "@" (I64.to_string idx)),
        DebugName.unnamed => String.concat "#" (I64.to_string idx),
    },
    Term.lam b typ body =>
        String.concat "(fn " (String.concat (binder_text b)
            (String.concat " : " (String.concat (dump_term typ)
                (String.concat " => " (String.concat (dump_term body) ")"))))),
    Term.app _f _a =>
        String.concat "(" (String.concat (dump_term (spine_head_of t)) (String.concat (dump_args (spine_args_of t)) ")")),
    Term.elim e =>
        String.concat "(elim " (String.concat (dump_term e.scrutinee) (String.concat (dump_minors e.minors) ")")),
    Term.ntv _n => String.concat "[ntv " (String.concat (show_term t) "]"),
    Term.con _c => String.concat "[con " (String.concat (show_term t) "]"),
    _ => show_term t,
}

def dump_args (args : List Term) : String := match args {
    List.empty => "",
    List.cons a rest => String.concat " " (String.concat (dump_term a) (dump_args rest)),
}

def dump_minors (ms : List Minor) : String := match ms {
    List.empty => "",
    List.cons m rest => match m {
        Minor.case body => String.concat " [case " (String.concat (dump_term body) (String.concat "]" (dump_minors rest))),
        Minor.impossible => String.concat " [impossible]" (dump_minors rest),
    },
}

/// The flag entry point wired into the build and test drivers. Unset means
/// the decl list goes through untouched.
pub def maybe_fold_static_dicts (decl_list : List Checked.Decl) : IO (List Checked.Decl) := do {
    let v <- get_env "MONAD_STATIC_DISPATCH";
    match v {
        Option.none => return decl_list,
        Option.some _ => return fold_decls decl_list,
    }
}
