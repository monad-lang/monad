/// Regression tests for the guarded #[inline] body embedding
/// (codegen/src/inline_embed.mo, plan M3 option A2). Run with the installed
/// nightly: monad test codegen/src/test/inline_embed_tests.mo
use lang::checked {Checked.Decl, Checked.Def}
use lang::construct {attr}
use lang::types {
    Attribute, DebugName, Identifier, Literal, NamePath, NumSuffix, Term, TypeConstraint, Visibility,
    binder_named, sentinel,
}
use lib::free_names {collect_referenced_names}
use lib::inline_embed {
    INLINE_MAX_NODES, InlineEntry, LamLevel, build_embed, eligible_entry, embed_decls, embed_walk,
    peel_chain, try_embed,
}
use llvm::strmap {str_map_empty, str_map_insert}
use std::map {HashMap}

def bare_npath (s : String) : NamePath := NamePath.mk (List.cons (Identifier.id s) List.empty)

def ref (name : String) : Term := Term.var sentinel (DebugName.named (Identifier.id name))

def nbound (i : I64) (name : String) : Term := Term.var i (DebugName.named (Identifier.id name))

def app (f : Term) (a : Term) : Term := Term.app f a

def app2 (f : Term) (a : Term) (b : Term) : Term := Term.app (Term.app f a) b

def app3 (f : Term) (a : Term) (b : Term) (c : Term) : Term := Term.app (Term.app (Term.app f a) b) c

def lam (arg : String) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id arg)) Term.hole body

def i64_ty : Term := Term.con (Con.mk (Identifier.id "I64") (bare_npath "I64") 0 List.empty)

def mk_def (name : String) (attrs : List Attribute) (constraints : List TypeConstraint) (body : Term) : Checked.Def :=
    Checked.Def.mk (bare_npath name) i64_ty body constraints attrs Visibility.package_private List.empty

def def_as_decl (d : Checked.Def) : Checked.Decl := Checked.Decl.def_cd d

def level (arg : String) : LamLevel :=
    LamLevel.mk List.empty (binder_named (Identifier.id arg)) Term.hole

/// The callee: `fn p1 => fn p2 => F64.add p1 p2`, binders p1/p2.
def inline_f_entry : InlineEntry :=
    InlineEntry.mk
        [level "p1", level "p2"]
        (app2 (ref "init.number::F64.add") (nbound 1 "p1") (nbound 0 "p2"))
        ["p1", "p2"]

def f_table : HashMap String InlineEntry :=
    str_map_insert "mod::f" inline_f_entry str_map_empty

def f_call : Term := app2 (ref "mod::f") (ref "X") (ref "Y")

/// True when `t` is `app (lam .. body) arg` nested `depth` times -- the
/// let-chain shape the emitter's let-beta case compiles as plain bindings.
def is_let_chain (t : Term) (depth : I64) : Bool :=
    if I64.lt depth 1
    then true
    else match t {
        Term.app f _a => match f {
            Term.lam _b _typ body => is_let_chain body (depth - 1),
            _ => false,
        },
        _ => false,
    }

def count_in (ns : List String) (name : String) : I64 := match ns {
    List.empty => 0,
    List.cons h rest => (if String.beq h name then 1 else 0) + count_in rest name,
}

def count_name (name : String) (t : Term) : I64 :=
    count_in (collect_referenced_names t List.empty) name

/// True when the node is still an ordinary call: outer app whose `fun` is
/// not a lambda (un-embedded shapes keep a var or app head).
def is_plain_call (t : Term) : Bool := match t {
    Term.app f _a => match f {
        Term.lam _b _typ _body => false,
        _ => true,
    },
    _ => false,
}

// ─── embedding fires ───────────────────────────────────────────────────

#[test]
def test_full_application_embeds_as_let_chain : Bool :=
    let result := try_embed f_table List.empty f_call in
    is_let_chain result 2 && I64.beq (count_name "mod::f" result) 0

#[test]
def test_each_arg_appears_exactly_once : Bool :=
    let result := try_embed f_table List.empty f_call in
    I64.beq (count_name "X" result) 1 && I64.beq (count_name "Y" result) 1

#[test]
def test_embed_walk_reaches_nested_sites : Bool :=
    let outer := app (ref "g") (app2 (ref "mod::f") (ref "X") (ref "Y")) in
    let result := embed_walk f_table List.empty outer in
    match result {
        Term.app _g arg => I64.beq (count_name "mod::f" result) 0 && is_let_chain arg 2,
        _ => false,
    }

// ─── arity guards ──────────────────────────────────────────────────────

#[test]
def test_under_application_skipped : Bool :=
    let call := app (ref "mod::f") (ref "X") in
    is_plain_call (try_embed f_table List.empty call)

#[test]
def test_over_application_embeds_exact_prefix : Bool :=
    let result := embed_walk f_table List.empty (app3 (ref "mod::f") (ref "X") (ref "Y") (ref "Z")) in
    match result {
        Term.app f z =>
            is_let_chain f 2 && I64.beq (count_name "Z" z) 1 && I64.beq (count_name "mod::f" result) 0,
        _ => false,
    }

// ─── the name-collision guard ──────────────────────────────────────────

#[test]
def test_colliding_binder_name_skips : Bool :=
    is_plain_call (try_embed f_table ["p1"] f_call)

#[test]
def test_disjoint_binder_names_embed : Bool :=
    is_let_chain (try_embed f_table ["q"] f_call) 2

// ─── eligibility ───────────────────────────────────────────────────────

#[test]
def test_annotated_def_is_eligible : Bool :=
    match eligible_entry (mk_def "mod::f" [attr "inline"] List.empty (lam "p1" (lam "p2" (ref "X")))) {
        Option.some _e => true,
        Option.none => false,
    }

#[test]
def test_unannotated_def_excluded : Bool :=
    match eligible_entry (mk_def "mod::f" List.empty List.empty (lam "p1" (ref "X"))) {
        Option.some _e => false,
        Option.none => true,
    }

#[test]
def test_native_def_excluded : Bool :=
    match eligible_entry (mk_def "mod::f" [attr "inline", attr "native"] List.empty (lam "p1" (ref "X"))) {
        Option.some _e => false,
        Option.none => true,
    }

#[test]
def test_constrained_def_excluded : Bool :=
    let c := TypeConstraint.mk (bare_npath "Copy") [Identifier.id "A"] in
    match eligible_entry (mk_def "mod::f" [attr "inline"] [c] (lam "p1" (ref "X"))) {
        Option.some _e => false,
        Option.none => true,
    }

#[test]
def test_self_recursive_def_excluded : Bool :=
    let body := lam "p1" (app (ref "mod::f") (nbound 0 "p1")) in
    match eligible_entry (mk_def "mod::f" [attr "inline"] List.empty body) {
        Option.some _e => false,
        Option.none => true,
    }

#[test]
def test_nullary_def_excluded : Bool :=
    match eligible_entry (mk_def "mod::f" [attr "inline"] List.empty (ref "X")) {
        Option.some _e => false,
        Option.none => true,
    }

#[partial]
def big_body (n : I64) : Term :=
    if I64.lt n 1
    then ref "X"
    else app (ref "g") (big_body (n - 1))

#[test]
def test_oversized_def_excluded : Bool :=
    let body := lam "p1" (big_body (INLINE_MAX_NODES + 10)) in
    match eligible_entry (mk_def "mod::f" [attr "inline"] List.empty body) {
        Option.some _e => false,
        Option.none => true,
    }

// ─── whole-decl rewriting ──────────────────────────────────────────────

#[test]
def test_embed_decls_rewrites_caller_only : Bool :=
    let callee := mk_def "mod::f" [attr "inline"] List.empty (lam "p1" (lam "p2" (app2 (ref "init.number::F64.add") (nbound 1 "p1") (nbound 0 "p2")))) in
    let caller := mk_def "mod::g" List.empty List.empty f_call in
    let result := embed_decls [def_as_decl callee, def_as_decl caller] in
    match result {
        List.cons _d1 rest => match rest {
            List.cons d2 _r => match d2 {
                Checked.Decl.def_cd def2 => match def2 {
                    Checked.Def.mk { term, .. } =>
                        is_let_chain term 2 && I64.beq (count_name "mod::f" term) 0,
                },
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }

#[test]
def test_embed_decls_no_inline_defs_passthrough : Bool :=
    let caller := mk_def "mod::g" List.empty List.empty f_call in
    let result := embed_decls [def_as_decl caller] in
    match result {
        List.cons d _r => match d {
            Checked.Decl.def_cd def1 => match def1 {
                Checked.Def.mk { term, .. } => is_plain_call term,
            },
            _ => false,
        },
        _ => false,
    }

// ─── peel / build round trip ───────────────────────────────────────────

#[test]
def test_peel_chain_counts_levels : Bool :=
    match peel_chain (lam "p1" (lam "p2" (ref "X"))) {
        Pair.pair levels _rest => I64.beq (List.length levels) 2,
    }

#[test]
def test_build_embed_round_trip : Bool :=
    match peel_chain (lam "p1" (lam "p2" (ref "X"))) {
        Pair.pair levels rest =>
            let built := build_embed levels [ref "A", ref "B"] rest in
            is_let_chain built 2 && I64.beq (count_name "A" built) 1 && I64.beq (count_name "B" built) 1,
    }
