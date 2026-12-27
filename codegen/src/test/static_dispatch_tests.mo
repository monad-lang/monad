/// Regression tests for the static dictionary projection fold
/// (codegen/src/static_dispatch.mo, plan M2). Run with the installed
/// nightly: monad test codegen/src/test/static_dispatch_tests.mo
use lang::checked {Checked.Decl, Checked.Def}
use lang::types {
    Attribute, Con, DebugName, Elim, Identifier, Literal, Minor, NamePath, NumSuffix, SortLevel,
    Term, TypeConstraint, Visibility, binder_named, sentinel,
}
use lib::kernel::mono {int_lit, reduce_with, step_head_with}
use lib::static_dispatch {
    dispatch_table, dump_term, fold_candidate, fold_term, lam_operator_result, term_has_dict_ref,
}
use llvm::strmap {str_map_empty, str_map_lookup}

def bare_npath (s : String) : NamePath := NamePath.mk (List.cons (Identifier.id s) List.empty)

def ref (name : String) : Term := Term.var sentinel (DebugName.named (Identifier.id name))

def nbound (i : I64) (name : String) : Term := Term.var i (DebugName.named (Identifier.id name))

def bound (i : I64) : Term := Term.var i DebugName.unnamed

def app (f : Term) (a : Term) : Term := Term.app f a

def app2 (f : Term) (a : Term) (b : Term) : Term := Term.app (Term.app f a) b

def app3 (f : Term) (a : Term) (b : Term) (c : Term) : Term := Term.app (Term.app (Term.app f a) b) c

def lam (arg : String) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id arg)) Term.hole body

def lam_typed (arg : String) (typ : Term) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id arg)) typ body

def f64_lit (s : String) : Term := Term.lit (Literal.flt s NumSuffix.f64)

def i64_ty : Term := Term.con (Con.mk (Identifier.id "I64") (bare_npath "I64") 0 List.empty)

def mk_def (name : String) (body : Term) : Checked.Def :=
    Checked.Def.mk (bare_npath name) i64_ty body ([] : List TypeConstraint)
        ([] : List Attribute) Visibility.package_private List.empty

def def_as_decl (d : Checked.Def) : Checked.Decl := Checked.Decl.def_cd d

// ─── the method-lambda redex shape ─────────────────────────────────────

/// `fn (a : A) => fn (b : A) => F64.sub a b` -- named bound vars, global-ref
/// binder types, qualified native ref.
def realistic_method : Term :=
    lam_typed "a" (ref "A")
        (lam_typed "b" (ref "A")
            (app2 (ref "init.number::F64.sub") (nbound 1 "a") (nbound 0 "b")))

def realistic_redex : Term := app2 realistic_method (ref "X") (ref "Y")

#[test]
def test_step_fires_on_realistic_redex : Bool :=
    match step_head_with str_map_empty realistic_redex {
        Option.some _ => true,
        Option.none => false,
    }

#[test]
def test_reduce_folds_realistic_redex : Bool :=
    String.beq (dump_term (reduce_with str_map_empty realistic_redex))
        (dump_term (app2 (ref "init.number::F64.sub") (ref "X") (ref "Y")))

// ─── the chain with a con-node dict body ───────────────────────────────

/// `fn dict => fn a => fn b => (elim dict [case (fn f => f a b)])` -- the
/// elim shim whose arm applies the projected field to the lam-bound args.
def elim_shim_body : Term :=
    lam "dict" (lam "a" (lam "b"
        (Term.elim (Elim.mk (bare_npath "__Dict_Add_F64") ([] : List SortLevel)
            ([] : List Term) ([] : List Term) Term.hole
            [Minor.case (lam "f" (app2 (bound 0) (nbound 2 "a") (nbound 1 "b")))]
            (bound 2)))))

/// The dict body as a con node: `Con.mk "<ind>.mk" … [field]`.
def con_dict_for (ind : String) (field : Term) : Term :=
    Term.con (Con.mk (Identifier.id (String.concat ind ".mk")) (bare_npath ind) 1
        (List.cons (Option.some field) List.empty))

def chain_call_q : Term :=
    app3 (ref "prelude::HAdd_A_A_A_add") (ref "init.number::__Dict_Add_F64") (int_lit 4) (int_lit 4)

def chain_defs_con_ref_field : List Checked.Decl := List.map def_as_decl [
    mk_def "prelude::HAdd_A_A_A_add" elim_shim_body,
    mk_def "init.number::__Dict_Add_F64" (con_dict_for "__Dict_Add_F64" (ref "init.number::Add_F64_add")),
    mk_def "init.number::Add_F64_add" realistic_method,
]

def chain_defs_con_inline_field : List Checked.Decl := List.map def_as_decl [
    mk_def "prelude::HAdd_A_A_A_add" elim_shim_body,
    mk_def "init.number::__Dict_Add_F64" (con_dict_for "__Dict_Add_F64" realistic_method),
]

def expected_direct_q : Term := app2 (ref "init.number::F64.sub") (int_lit 4) (int_lit 4)

#[test]
def test_con_chain_ref_field : Bool :=
    let folded := fold_candidate (dispatch_table chain_defs_con_ref_field) chain_call_q in
    String.beq (dump_term folded) (dump_term expected_direct_q)

#[test]
def test_con_chain_inline_field : Bool :=
    let folded := fold_candidate (dispatch_table chain_defs_con_inline_field) chain_call_q in
    String.beq (dump_term folded) (dump_term expected_direct_q)

// ─── exact replica of the real elaborated shapes ────────────────────────
// Shapes transcribed from the elaborator's own output: the promoted
// dispatch shim projects the field and applies it OUTSIDE the elim, with
// class-param-typed binders; the concrete instance method carries
// concrete carrier-typed binders.

/// The real promoted dispatch shim:
/// `fn dict : _ => fn a : A => fn b : A => (elim dict [case (fn f => f)]) a b`.
def shim_body_for (ind : String) : Term :=
    lam "dict" (lam_typed "a" (ref "A") (lam_typed "b" (ref "A")
        (app2 (Term.elim (Elim.mk (bare_npath ind) ([] : List SortLevel)
            ([] : List Term) ([] : List Term) Term.hole
            [Minor.case (lam "f" (nbound 0 "f"))]
            (nbound 2 "dict")))
            (nbound 1 "a") (nbound 0 "b"))))

/// The concrete instance method: `fn a : F64 => fn b : F64 => <native> a b`.
def method_lam (carrier : String) (native : String) : Term :=
    lam_typed "a" (ref carrier)
        (lam_typed "b" (ref carrier)
            (app2 (ref native) (nbound 1 "a") (nbound 0 "b")))

/// The verbatim before-term of a recursive loop over class ops
/// (`acc + 1.5 * 2.0 - 0.25`), transcribed from the elaborator's output.
def real_loop_body : Term :=
    lam_typed "n" (ref "I64")
        (lam_typed "acc" (ref "F64")
            (Term.elim (Elim.mk (bare_npath "Bool") ([] : List SortLevel)
                ([] : List Term) ([] : List Term) Term.hole
                [Minor.case (nbound 0 "acc"),
                    Minor.case (app2 (ref "zz_scratch::class_ops_loop")
                        (app2 (ref "init.number::I64.sub") (nbound 1 "n") (int_lit 1))
                        (app3 (ref "prelude::HSub_A_A_A_sub") (ref "init.number::__Dict_Sub_F64")
                            (app3 (ref "prelude::HAdd_A_A_A_add") (ref "init.number::__Dict_Add_F64")
                                (nbound 0 "acc")
                                (app3 (ref "prelude::HMul_A_A_A_mul") (ref "init.number::__Dict_Mul_F64")
                                    (f64_lit "1.5") (f64_lit "2.0")))
                            (f64_lit "0.25")))]
                (app2 (ref "init.number::I64.lt") (nbound 1 "n") (int_lit 1)))))

def real_replica_decls : List Checked.Decl := List.map def_as_decl [
    mk_def "zz_scratch::class_ops_loop" real_loop_body,
    mk_def "prelude::HSub_A_A_A_sub" (shim_body_for "__Dict_Sub_F64"),
    mk_def "prelude::HAdd_A_A_A_add" (shim_body_for "__Dict_Add_F64"),
    mk_def "prelude::HMul_A_A_A_mul" (shim_body_for "__Dict_Mul_F64"),
    mk_def "init.number::__Dict_Sub_F64" (con_dict_for "__Dict_Sub_F64" (ref "init.number::Sub_F64_sub")),
    mk_def "init.number::__Dict_Add_F64" (con_dict_for "__Dict_Add_F64" (ref "init.number::Add_F64_add")),
    mk_def "init.number::__Dict_Mul_F64" (con_dict_for "__Dict_Mul_F64" (ref "init.number::Mul_F64_mul")),
    mk_def "init.number::Sub_F64_sub" (method_lam "F64" "init.number::F64.sub"),
    mk_def "init.number::Add_F64_add" (method_lam "F64" "init.number::F64.add"),
    mk_def "init.number::Mul_F64_mul" (method_lam "F64" "init.number::F64.mul"),
]

/// The bottom-up walk must fold every class-op call in the body to its
/// direct native call -- no dictionary reference and no lambda left in
/// operator position anywhere. (This is the regression test for the
/// partial-application-prefix bug: firing on `HAdd dict` prefixes replaced
/// them with unapplied method lambdas and left redexes in the IR.)
#[test]
def test_replica_folds_fully : Bool :=
    let table := dispatch_table real_replica_decls in
    let hmul := app3 (ref "prelude::HMul_A_A_A_mul") (ref "init.number::__Dict_Mul_F64")
        (f64_lit "1.5") (f64_lit "2.0") in
    let f1 := fold_term table hmul in
    let ok1 := String.beq (dump_term f1)
        (dump_term (app2 (ref "init.number::F64.mul") (f64_lit "1.5") (f64_lit "2.0"))) in
    let folded := fold_term table real_loop_body in
    let ok2 := Bool.not (term_has_dict_ref folded) in
    let ok3 := Bool.not (lam_operator_result f1) in
    let ok4 := String.contains (dump_term folded) "F64.sub@-1"
        && String.contains (dump_term folded) "F64.add@-1"
        && String.contains (dump_term folded) "F64.mul@-1" in
    ok1 && ok2 && ok3 && ok4

// ─── recursive-instance cycle (the Clone (List A) shape) ────────────────

/// The class dispatch shim: `fn dict => fn x => (elim dict [case (fn c => c)]) x`.
def cycle_shim : Term :=
    lam "dict" (lam "x"
        (app (Term.elim (Elim.mk (bare_npath "__Dict_Clone_List_String") ([] : List SortLevel)
            ([] : List Term) ([] : List Term) Term.hole
            [Minor.case (lam "c" (nbound 0 "c"))]
            (nbound 1 "dict")))
            (nbound 0 "x")))

/// The promoted method of a recursive instance: its body calls the dispatch
/// again with the instance's own dictionary -- the reference cycle that
/// sent the reducer's delta chase into unbounded recursion (measured
/// SIGSEGV on `Clone.clone` of a `List String`) before the table prune.
def cycle_method : Term :=
    lam "xs" (app2 (ref "init.clone::Clone_A_clone")
        (ref "init.clone::__Dict_Clone_List_String") (nbound 0 "xs"))

def cycle_decls : List Checked.Decl := List.map def_as_decl [
    mk_def "init.clone::Clone_A_clone" cycle_shim,
    mk_def "init.clone::__Dict_Clone_List_String"
        (con_dict_for "__Dict_Clone_List_String" (ref "init.clone::Clone_List_String_clone")),
    mk_def "init.clone::Clone_List_String_clone" cycle_method,
]

/// Cycle members are pruned from the table; the dispatch shim (not in the
/// cycle) stays; the recursive call site folds to nothing and keeps its
/// original term -- and the fold terminates instead of overflowing the
/// stack.
#[test]
def test_recursive_defs_are_pruned : Bool :=
    let table := dispatch_table cycle_decls in
    let ok1 := match str_map_lookup "init.clone::Clone_List_String_clone" table {
        Option.none => true,
        Option.some _b => false,
    } in
    let ok2 := match str_map_lookup "init.clone::__Dict_Clone_List_String" table {
        Option.none => true,
        Option.some _b => false,
    } in
    let ok3 := match str_map_lookup "init.clone::Clone_A_clone" table {
        Option.some _b => true,
        Option.none => false,
    } in
    let call := app2 (ref "init.clone::Clone_A_clone")
        (ref "init.clone::__Dict_Clone_List_String") (nbound 0 "xs") in
    let folded := fold_candidate table call in
    let ok4 := String.beq (dump_term folded) (dump_term call) in
    ok1 && ok2 && ok3 && ok4
