use std::list {}
use lib::core_eval {basic_native_table, eval}
use lib::core_ir {CoreIr, IrLit}
use lang::core_value {
    GlobalTable, Value, env_nil, global_cache_new, global_table_len,
}
use lib::lower_core_ir {LowerCtx, lower_ctx_from_decls, lower_root}
use lang::types {case_minors,
    Attribute, DebugName, Decl, Elim, InductConstructor, ModulePath, NamePath, Param,
    Term, binder_explicit, def_d, i64, id, ident, if_, inductive_d, many, match_, num,
    open_d, open_only, package_private,
}

/// End-to-end tests: real checked `Term` -> `LowerCtx` (built via
/// `lang.lower_core_ir.lower_ctx_from_decls`, which itself calls
/// `lang.scope.build_scope_from_decls` -- the same machinery the actual
/// self-hosted type checker's module loader uses) -> `lang.lower_core_ir`
/// -> `lang.core_eval`. Where `lang/core_eval.mo`'s own tests hand-build
/// `CoreIr` directly (exercising only the evaluator), and
/// `lang/lower_core_ir.mo`'s own tests exercise only pure helpers with no
/// real `Scope`, these tests hand-build checked `Term`/`Decl` values (the
/// same de-Bruijn shape `lang/typecheck/infer.mo` actually produces --
/// see e.g. `lang/tests/scope_tests.mo` for the same
/// hand-built-`Decl`-against-real-`Scope`-machinery style) and drive the
/// *whole* new pipeline through `lang.scope`'s real name/inductive
/// resolution, proving `lang/lower_core_ir.mo` actually integrates with
/// it, not just with its own mocks.
///
/// This is deliberately not "parse real .mo source text" end-to-end --
/// that would additionally exercise the surface parser and the
/// TermV0->Term elaborator, neither of which this evaluator plan is
/// about. Hand-building the checked `Term` is exactly what a real
/// `Def.term` already looks like post-elaboration (de Bruijn locals,
/// `Term.var sentinel (DebugName.named id)` for anything free) -- see
/// `lang/typecheck/infer.mo:329-343`.
///
/// Note: `lang/lower_core_ir.mo`'s `LowerCtx` reads def bodies from its
/// own flat `List Def` (built by `lower_ctx_from_decls` from these same
/// `decl_list`), not from `Scope`/`scope_resolve_name` -- confirmed directly
/// that `lang/scope.mo`'s `build_scope_def` always stores `body :=
/// Term.hole` in scope, never the real `Def.term`. See
/// `lang/lower_core_ir.mo`'s own doc comment.

def sentinel : I64 := -1

def mp1 (s : String) : ModulePath := ModulePath.mk [Identifier.id s]

def np1 (s : String) : NamePath := NamePath.mk [Identifier.id s]

def named (s : String) : DebugName := DebugName.named (Identifier.id s)

def free_var (s : String) : Term := Term.var sentinel (named s)

def num (n : I64) : Term := Term.lit (Literal.num n NumSuffix.i64)

def def_decl (name : String) (term : Term) : Decl :=
    Decl.def_d (Def.mk (np1 name) Term.hole term List.empty List.empty Visibility.package_private List.empty)

def build_ctx (decl_list : List Decl) : LowerCtx :=
    lower_ctx_from_decls (mp1 "test") decl_list

/// Lower `root`'s body against `ctx` and evaluate it to a `Value`,
/// against the (real, worklist-built) `GlobalTable` `lower_root` returns.
def lower_and_run (ctx : LowerCtx) (root : String) : Option Value :=
    match lower_root ctx (np1 root) {
        Result.err _ => Option.none,
        Result.ok pr => run_lowered pr,
    }

def run_lowered (pr : Pair CoreIr GlobalTable) : Option Value :=
    match pr {
        Pair.pair ir globals =>
            match eval ir Env.env_nil globals basic_native_table (global_cache_new (global_table_len globals)) {
                Pair.pair r _ =>
                    match r {
                        Result.ok v => Option.some v,
                        Result.err _ => Option.none,
                    },
            },
    }

def value_num_is (v : Value) (expected : I64) : Bool :=
    match v {
        Value.v_lit l => irlit_num_is l expected,
        _ => false,
    }

def irlit_num_is (l : IrLit) (expected : I64) : Bool :=
    match l {
        IrLit.ir_num n _ => I64.beq n expected,
        _ => false,
    }

def opt_value_num_is (ov : Option Value) (expected : I64) : Bool :=
    match ov {
        Option.some v => value_num_is v expected,
        Option.none => false,
    }

// ─── Test 1: an escaping closure that captures an outer global's arg ───
// The exact shape the OLD self-hosted evaluator (lang/eval.mo) gets
// wrong: `const_fn` returns an inner lambda that must still see the
// outer lambda's parameter once applied later, from a completely
// different call site (`main`'s own environment, not const_fn's).

def const_fn_term : Term :=
    // fn x => fn y => x
    Term.lam (binder_explicit (named "x")) Term.hole
        (Term.lam (binder_explicit (named "y")) Term.hole
            (Term.var 1 (named "x")))

def closure_main_term : Term :=
    // const_fn 111 222 -- must yield 111, proving the inner lambda closed
    // over x=111 rather than reading whatever's live at the *application*
    // site.
    Term.app (Term.app (free_var "const_fn") (num 111)) (num 222)

def closure_test_decls : List Decl :=
    [def_decl "const_fn" const_fn_term, def_decl "main" closure_main_term]

#[test]
def test_escaping_closure_captures_global_arg_end_to_end : Bool :=
    opt_value_num_is (lower_and_run (build_ctx closure_test_decls) "main") 111

// ─── Test 2: self-recursive addition over a hand-built 2-constructor ───
// inductive, dispatched through match_ -- the two other gaps found in
// the old evaluator (erecursor was an unevaluated stub; econst had no
// real global table at all).

def mynat_path : NamePath := np1 "MyNat"

def z_ctor : InductConstructor := InductConstructor.mk (np1 "z") List.empty Term.hole
def s_ctor : InductConstructor := InductConstructor.mk (np1 "s") List.empty Term.hole

def mynat_decl : Decl :=
    Decl.inductive_d (Inductive.mk mynat_path List.empty Term.hole [z_ctor, s_ctor] List.empty Visibility.package_private)

def mynat_z : Term := Term.con (Con.mk (Identifier.id "z") mynat_path 0 List.empty)

def mynat_s (n : Term) : Term := Term.con (Con.mk (Identifier.id "s") mynat_path 1 [Option.some n])

/// def my_add (a b : MyNat) : MyNat := match a { z => b, s n => s (my_add n b) }
def my_add_term : Term :=
    Term.lam (binder_explicit (named "a")) Term.hole
        (Term.lam (binder_explicit (named "b")) Term.hole
            (Term.lit (Literal.match_
                (Term.var 1 (named "a"))
                [
                    MatchCase.mk (Identifier.id "z") List.empty (Term.var 0 (named "b")) Option.none Option.none,
                    MatchCase.mk (Identifier.id "s") [Identifier.id "n"]
                        (mynat_s (Term.app (Term.app (free_var "my_add") (Term.var 0 (named "n"))) (Term.var 1 (named "b")))) Option.none Option.none,
                ])))

def two_term : Term := mynat_s (mynat_s mynat_z)
def one_term : Term := mynat_s mynat_z

def add_main_term : Term :=
    // my_add 2 1 -- should reduce to 3 = s (s (s z))
    Term.app (Term.app (free_var "my_add") two_term) one_term

def recursion_test_decls : List Decl :=
    [mynat_decl, def_decl "my_add" my_add_term, def_decl "main" add_main_term]

/// Count how deep a `s (s (... z))` chain goes -- `z`'s tag is 0 (first
/// declared), `s`'s tag is 1 (second declared), matching `mynat_decl`'s
/// constructor order.
#[partial]
def count_succ (v : Value) : Option I64 :=
    match v {
        Value.v_con tag args =>
            if I64.beq tag 0
            then Option.some 0
            else count_succ_s args,
        _ => Option.none,
    }

#[partial]
def count_succ_s (args : List Value) : Option I64 :=
    match args {
        List.cons inner _ =>
            match count_succ inner {
                Option.some n => Option.some (n + 1),
                Option.none => Option.none,
            },
        List.empty => Option.none,
    }

#[test]
def test_self_recursive_match_over_custom_inductive_end_to_end : Bool :=
    match lower_and_run (build_ctx recursion_test_decls) "main" {
        Option.some v =>
            match count_succ v {
                Option.some n => I64.beq n 3,
                Option.none => false,
            },
        Option.none => false,
    }

// ─── Test 3: if, end-to-end through lower_root/eval ─────────────────────
// `lower_if` compiles `Literal.if_` straight to `match_` against Bool's
// two well-known tags (true=0, false=1 -- hardcoded, matching
// lang/core_eval.mo's `bool_value`; see both files' doc comments), so it
// doesn't itself need Bool registered in scope -- but the *condition*
// here is a real `true` constructor VALUE (`Term.con`), and lowering a
// `Con` always resolves its inductive via `scope_find_inductive`
// (`lower_con`), so a minimal `Bool` inductive `Decl` is still needed for
// this specific test term to lower at all.

def bool_path : NamePath := np1 "Bool"
def true_ctor : InductConstructor := InductConstructor.mk (np1 "true") List.empty Term.hole
def false_ctor : InductConstructor := InductConstructor.mk (np1 "false") List.empty Term.hole

def bool_decl : Decl :=
    Decl.inductive_d (Inductive.mk bool_path List.empty Term.hole [true_ctor, false_ctor] List.empty Visibility.package_private)

def bool_true : Term := Term.con (Con.mk (Identifier.id "true") bool_path 0 List.empty)

/// if true then 100 else 200
def if_main_term : Term := Term.lit (Literal.if_ bool_true (num 100) (num 200))

def if_test_decls : List Decl := [bool_decl, def_decl "main" if_main_term]

#[test]
def test_if_end_to_end : Bool :=
    opt_value_num_is (lower_and_run (build_ctx if_test_decls) "main") 100

// ─── Test 4: a point-free (unapplied) constructor reference ────────────
// `lang/lower_core_ir.mo`'s `lower_free_var_fallback` -- a nullary
// constructor referenced as a bare VALUE (never applied at this
// occurrence, e.g. `List.empty` used directly as a function's own
// return value) has no `scope_resolve_name` def-name entry, only a
// `scope_find_inductive` constructor-table one. Mirrors the exact shape
// `reflect_type_info!`'s meta-eval hits constantly (every real
// `List`-processing stdlib function's own empty-case body).

def mylist_path : NamePath := np1 "MyList"
def mynil_ctor : InductConstructor := InductConstructor.mk (np1 "mynil") List.empty Term.hole
def hd_param : Param := Param.mk (Identifier.id "hd") Term.hole Multiplicity.many Option.none List.empty
def tl_param : Param := Param.mk (Identifier.id "tl") Term.hole Multiplicity.many Option.none List.empty

def mycons_ctor : InductConstructor :=
    InductConstructor.mk (np1 "mycons") [hd_param, tl_param] Term.hole

def mylist_decl : Decl :=
    Decl.inductive_d (Inductive.mk mylist_path List.empty Term.hole [mynil_ctor, mycons_ctor] List.empty Visibility.package_private)

/// `def empty_case (n : I64) : MyList := MyList.mynil` -- ignores its
/// own arg entirely and returns the bare, unapplied nullary
/// constructor -- exactly the shape a `List.map`/`List.filter`-style
/// function's own empty-input case takes.
def empty_case_term : Term :=
    Term.lam (binder_explicit (named "n")) Term.hole (free_var "MyList.mynil")

def point_free_ctor_test_decls : List Decl :=
    [mylist_decl, def_decl "empty_case" empty_case_term, def_decl "main" (Term.app (free_var "empty_case") (num 0))]

#[test]
def test_point_free_nullary_constructor_reference_end_to_end : Bool :=
    match lower_and_run (build_ctx point_free_ctor_test_decls) "main" {
        Option.some v => is_con_with_tag_and_arity v 0 0,
        Option.none => false,
    }

def is_con_with_tag_and_arity (v : Value) (expected_tag : I64) (expected_arity : I64) : Bool :=
    match v {
        Value.v_con tag args => I64.beq tag expected_tag && I64.beq (List.length args) expected_arity,
        _ => false,
    }

// ─── Test 4b: a wildcard match arm against a non-nullary constructor ──
// Regression for a real bug: `lower_one_match_arm`'s synthesized arms
// (wildcard-filled or `match_fail`) used to hardcode `MatchArm.arm 0 ..`
// regardless of the matched constructor's actual field count. At run
// time `core_eval.mo`'s `dispatch_arm` requires `bind_count == List.length
// args` to extend the environment, so dispatching `mycons hd tl` (2
// fields) into a `_ => ..` arm that never names `hd`/`tl` tripped
// `ce_arity_mismatch expected=0 got=2` even though the arm's body
// references no bound locals at all. Fixed by sizing synthesized arms
// from `ctor_field_count ctor`, not a hardcoded `0`.
def mylist_nil : Term := Term.con (Con.mk (Identifier.id "mynil") mylist_path 0 List.empty)

def mylist_cons (hd : Term) (tl : Term) : Term :=
    Term.con (Con.mk (Identifier.id "mycons") mylist_path 1 [Option.some hd, Option.some tl])

def wildcard_arity_match_term : Term :=
    Term.lit (Literal.match_
        (mylist_cons (num 1) mylist_nil)
        [
            MatchCase.mk (Identifier.id "mynil") List.empty (num 0) Option.none Option.none,
            MatchCase.mk (Identifier.id "_") List.empty (num 99) Option.none Option.none,
        ])

def wildcard_arity_test_decls : List Decl :=
    [mylist_decl, def_decl "main" wildcard_arity_match_term]

#[test]
def test_wildcard_match_arm_against_nonnullary_constructor_end_to_end : Bool :=
    opt_value_num_is (lower_and_run (build_ctx wildcard_arity_test_decls) "main") 99

// ─── Test 5: a native-attributed stub def referenced as a free var ────
// `lang/lower_core_ir.mo`'s `lower_one_global` -- `#[native i64_add]
// def add_native (a b : I64) : I64` (no `:=` body at all -- mirrors
// EVERY real native stdlib def, e.g. `init/string.mo`'s own
// `#[native string_concat] def String.concat (a b : String) : String`)
// parses to `.term = lam a (lam b Term.hole)`; calling it must resolve
// via `GlobalDef.gd_native`, not try (and fail) to lower that
// placeholder `Term.hole` as an ordinary body.

def native_attr : List Attribute := [Attribute.mk (Identifier.id "native") [AttrArg.ident (Identifier.id "i64_add")]]

def add_native_term : Term := Term.lam (binder_explicit (named "a")) Term.hole (Term.lam (binder_explicit (named "b")) Term.hole Term.hole)
def add_native_decl : Decl := Decl.def_d (Def.mk (np1 "add_native") Term.hole add_native_term List.empty native_attr Visibility.package_private List.empty)

def native_stub_main_term : Term :=
    // add_native 3 4 -- should reduce to 7 via the SAME i64_add native
    // `add_one_term`'s own hand-lowered `Term.ntv` uses directly.
    Term.app (Term.app (free_var "add_native") (num 3)) (num 4)

def native_stub_test_decls : List Decl :=
    [add_native_decl, def_decl "main" native_stub_main_term]

#[test]
def test_native_attributed_stub_def_referenced_as_free_var_end_to_end : Bool :=
    opt_value_num_is (lower_and_run (build_ctx native_stub_test_decls) "main") 7

// ─── Test 6: a BARE (`open`-aliased) constructor reference used as a ───
// global -- `lang/lower_core_ir.mo`'s `lower_one_global` own new
// fallback. Different from Test 4: `open MyList {mynil}` makes bare
// "mynil" (no "MyList." qualifier at all) resolve SUCCESSFULLY via
// `scope_resolve_name` (unlike Test 4's "MyList.mynil", which fails
// outright and goes through `lower_free_var`'s OWN fallback instead) --
// but the resolved path still has no ordinary `Def`, so it's
// `lower_one_global` (reached once `process_pending`'s worklist tries
// to lower the INTERNED global's own body), not `lower_free_var`, that
// has to fall back to constructor-owner lookup. Mirrors the exact
// shape `std/derive.mo`'s `open Decl {d_def, d_instance}` hits.

def open_mynil_decl : Decl := Decl.open_d mylist_path (OpenFilter.open_only [Identifier.id "mynil"])

def bare_ctor_global_test_decls : List Decl :=
    [mylist_decl, open_mynil_decl, def_decl "empty_case" (Term.lam (binder_explicit (named "n")) Term.hole (free_var "mynil")), def_decl "main" (Term.app (free_var "empty_case") (num 0))]

#[test]
def test_bare_open_aliased_constructor_reference_as_global_end_to_end : Bool :=
    match lower_and_run (build_ctx bare_ctor_global_test_decls) "main" {
        Option.some v => is_con_with_tag_and_arity v 0 0,
        Option.none => false,
    }

// ─── Test 7: a 3-field constructor match, extracting the MIDDLE field ──
// Every existing fixture above only matches 0-2-field constructors --
// `init/meta.mo`'s `field_info (name) (typ) (attrs)` (3 fields) is the
// first real 3+-field constructor match this evaluator has been
// exercised against. Isolates whether multi-field binder-index
// assignment is correct in general (independent of
// `reflect_type_info!`'s own much larger call graph).

def triple_path : NamePath := np1 "Triple"
def a_param : Param := Param.mk (Identifier.id "a") Term.hole Multiplicity.many Option.none List.empty
def b_param : Param := Param.mk (Identifier.id "b") Term.hole Multiplicity.many Option.none List.empty
def c_param : Param := Param.mk (Identifier.id "c") Term.hole Multiplicity.many Option.none List.empty
def triple_ctor : InductConstructor := InductConstructor.mk (np1 "triple_mk") [a_param, b_param, c_param] Term.hole
def triple_decl : Decl := Decl.inductive_d (Inductive.mk triple_path List.empty Term.hole [triple_ctor] List.empty Visibility.package_private)

def triple_con (x y z : Term) : Term :=
    Term.con (Con.mk (Identifier.id "triple_mk") triple_path 3 [Option.some x, Option.some y, Option.some z])

/// `def get_b (t : Triple) : I64 := match t { triple_mk a b c => b }`
def get_b_term : Term :=
    Term.lam (binder_explicit (named "t")) Term.hole
        (Term.lit (Literal.match_
            (Term.var 0 (named "t"))
            [MatchCase.mk (Identifier.id "triple_mk") [Identifier.id "a", Identifier.id "b", Identifier.id "c"] (Term.var 1 (named "b")) Option.none Option.none]))

def get_b_main_term : Term :=
    Term.app (free_var "get_b") (triple_con (num 10) (num 20) (num 30))

def three_field_test_decls : List Decl :=
    [triple_decl, def_decl "get_b" get_b_term, def_decl "main" get_b_main_term]

#[test]
def test_three_field_constructor_match_extracts_middle_field : Bool :=
    opt_value_num_is (lower_and_run (build_ctx three_field_test_decls) "main") 20

// ─── Test 8: the four attribute-parsing natives (ids 8-11) ─────────────
// `motes/clap`'s `derive_cli_meta` scans `FieldInfo.attrs` strings such as
// `arg(short:="v",help:="...")`; it needs the same byte-oriented String
// primitives the Rust host already exposes in `PURE_NATIVES`.

def str_term (s : String) : CoreIr := CoreIr.lit (IrLit.ir_str s)
def int_term (n : I64) : CoreIr := CoreIr.lit (IrLit.ir_num n NumSuffix.i64)

def eval_native (id : I64) (args : List CoreIr) : Option Value :=
    match eval (CoreIr.ntv id args) Env.env_nil (GlobalTable.global_table List.empty) basic_native_table (global_cache_new 0) {
        Pair.pair r _ =>
            match r {
                Result.ok v => Option.some v,
                Result.err _ => Option.none,
            },
    }

def value_str_is (v : Value) (expected : String) : Bool :=
    match v {
        Value.v_lit l => match l {
            IrLit.ir_str s => String.beq s expected,
            _ => false,
        },
        _ => false,
    }

def value_bool_is (v : Value) (expected : Bool) : Bool :=
    match v {
        Value.v_con tag _ =>
            if expected then I64.beq tag 0 else I64.beq tag 1,
        _ => false,
    }

#[test]
def test_ntv_string_length : Bool :=
    match eval_native 8 [str_term "hello"] {
        Option.some v => value_num_is v 5,
        Option.none => false,
    }

#[test]
def test_ntv_string_slice : Bool :=
    match eval_native 9 [str_term "hello", int_term 1, int_term 3] {
        Option.some v => value_str_is v "ell",
        Option.none => false,
    }

#[test]
def test_ntv_string_drop : Bool :=
    match eval_native 10 [int_term 2, str_term "hello"] {
        Option.some v => value_str_is v "llo",
        Option.none => false,
    }

#[test]
def test_ntv_string_starts_with : Bool :=
    match eval_native 11 [str_term "he", str_term "hello"] {
        Option.some v => value_bool_is v true,
        Option.none => false,
    }

#[test]
def test_ntv_string_starts_with_false : Bool :=
    match eval_native 11 [str_term "xx", str_term "hello"] {
        Option.some v => value_bool_is v false,
        Option.none => false,
    }

// ─── Test 7: a TYPE NAME in value position ──────────────────────────────
// `idT I64 5`: `I64` has no `Def` and no constructor, so `lower_one_global`
// used to push `gd_unresolved` and forcing it raised
// `ce_unresolved_global`. A type's own name is an inert sort value now,
// mirroring the immediate codegen emits for the same reference.

def i64_decl : Decl :=
    Decl.inductive_d (Inductive.mk (np1 "I64") List.empty Term.hole List.empty List.empty Visibility.package_private)

/// def idT (T : Type) (x : T) : T := x
def idt_decl : Decl :=
    def_decl "idT"
        (Term.lam (binder_explicit (named "T")) Term.hole
            (Term.lam (binder_explicit (named "x")) Term.hole (Term.var 0 (named "x"))))

def type_arg_main_term : Term :=
    Term.app (Term.app (free_var "idT") (free_var "I64")) (num 5)

def type_arg_test_decls : List Decl :=
    [i64_decl, idt_decl, def_decl "main" type_arg_main_term]

#[test]
def test_inductive_name_as_type_argument_end_to_end : Bool :=
    opt_value_num_is (lower_and_run (build_ctx type_arg_test_decls) "main") 5

// ─── An `Elim` over a three-constructor type runs each arm ─────────────
// The checker returns `Term.elim`; `lower_core_ir` compiles it to one arm per
// constructor, binding each minor's fields (`elim_lower.elim_arms`).

def tri_path : NamePath := np1 "Tri"
def p_param : Param := Param.mk (Identifier.id "p") Term.hole Multiplicity.many Option.none List.empty
def q_param : Param := Param.mk (Identifier.id "q") Term.hole Multiplicity.many Option.none List.empty
def tri_decl : Decl :=
    Decl.inductive_d (Inductive.mk tri_path List.empty Term.hole
        [InductConstructor.mk (np1 "ta") List.empty Term.hole,
            InductConstructor.mk (np1 "tb") [p_param] Term.hole,
            InductConstructor.mk (np1 "tc") [p_param, q_param] Term.hole]
        List.empty Visibility.package_private)

/// `fn t => elim t { ta => 1, tb p => p, tc p q => q }`
def pick_term : Term :=
    let minors : List Term := [
        num 1,
        Term.lam (binder_explicit (named "p")) Term.hole (Term.var 0 (named "p")),
        Term.lam (binder_explicit (named "p")) Term.hole
            (Term.lam (binder_explicit (named "q")) Term.hole (Term.var 0 (named "q"))),
    ] in
    let e : Elim := Elim.mk tri_path List.empty List.empty List.empty Term.hole (case_minors minors) (Term.var 0 (named "t")) in
    Term.lam (binder_explicit (named "t")) Term.hole (Term.elim e)

def tri_con (name : String) (args : List Term) : Term :=
    Term.con (Con.mk (Identifier.id name) tri_path (List.length args) (List.map (fn (a : Term) => Option.some a) args))

def tri_decls (arg : Term) : List Decl :=
    [tri_decl, def_decl "pick" pick_term, def_decl "main" (Term.app (free_var "pick") arg)]

#[test]
def test_elim_over_three_constructors_runs_each_arm : Bool :=
    opt_value_num_is (lower_and_run (build_ctx (tri_decls (tri_con "ta" List.empty))) "main") 1
        && opt_value_num_is (lower_and_run (build_ctx (tri_decls (tri_con "tb" [num 7]))) "main") 7
        && opt_value_num_is (lower_and_run (build_ctx (tri_decls (tri_con "tc" [num 8, num 9]))) "main") 9

// ─── Test: a qualified constructor spelling names its OWN inductive ──
//
// Regression for a real miscompile. `find_ctor_tag_arity` used to resolve
// a point-free constructor reference by its BARE name alone, across every
// inductive in scope, taking the lowest-sorting owner. 29 constructor
// names in this tree are owned by more than one inductive, so a
// `SameSite { lax, strict, none }` (`motes/http/src/cookie.mo`) anywhere
// in the loaded program captured every `Option.none` in it: `none` sorted
// below `Option`, the lowered `con` carried `SameSite.none`'s tag 2, and
// the evaluator reported `ce_case_index_out_of_bounds 2` when the `Option`
// match dispatched on it.
//
// That one collision blocked every module importing BOTH a `moon` surface
// and the `weaver` chain (both reach `http::cookie` through different
// paths), with no diagnostic naming the constructor -- it surfaced as
// `meta_eval_invoke: ... ce_case_index_out_of_bounds 2` on a derive two
// motes away. The fix reads the spelling's own qualifier first, exactly
// as the type checker's `con_owner_name` already does for a match
// scrutinee.
//
// The fixture: `Option` and `SameSite`-alike share a constructor name
// `none`, `Option`'s tag for it is 1 and the decoy's is 2, so resolving by
// bare name alone is a visible miscompile rather than a hidden one.

/// `Option`'s own two constructors, in `init/prelude.mo`'s order.
def option_path : NamePath := np1 "Option"
def option_none_ctor : InductConstructor := InductConstructor.mk (np1 "none") List.empty Term.hole
def v_param : Param := Param.mk (Identifier.id "v") Term.hole Multiplicity.many Option.none List.empty
def option_some_ctor : InductConstructor := InductConstructor.mk (np1 "some") [v_param] Term.hole

def option_decl : Decl :=
    Decl.inductive_d (Inductive.mk option_path List.empty Term.hole
        [option_none_ctor, option_some_ctor] List.empty Visibility.package_private)

/// The decoy: a three-constructor enum whose `none` is tag 2. Its path
/// (`AAA`, so it sorts FIRST) is what used to win the bare-name scan.
def decoy_path : NamePath := np1 "AAA"
def decoy_decl : Decl :=
    Decl.inductive_d (Inductive.mk decoy_path List.empty Term.hole
        [InductConstructor.mk (np1 "lax") List.empty Term.hole,
            InductConstructor.mk (np1 "strict") List.empty Term.hole,
            InductConstructor.mk (np1 "none") List.empty Term.hole]
        List.empty Visibility.package_private)

/// `fn o => elim o { none => 0, some x => x }` -- a two-arm `Option`
/// elimination, the shape the real collision broke. Minors are POSITIONAL
/// in constructor-declaration order (`Option` declares `none` then `some`),
/// so arm 0 is the `none` body and arm 1 binds `x`.
def option_case_term : Term :=
    let minors : List Term := [
        num 0,
        Term.lam (binder_explicit (named "x")) Term.hole (Term.var 0 (named "x")),
    ] in
    let e : Elim :=
        Elim.mk option_path List.empty List.empty List.empty Term.hole
            (case_minors minors) (Term.var 0 (named "o")) in
    Term.lam (binder_explicit (named "o")) Term.hole (Term.elim e)

/// The scrutinee is the QUALIFIED point-free reference `Option.none` --
/// the spelling whose qualifier the fix reads. `Term.con` cannot be used
/// here: a `Term.con` carries its owner in `typ_name`, so only the free
/// `Term.var` shape exercises the bug.
def qualified_none_test_decls : List Decl :=
    [option_decl, decoy_decl, def_decl "pick" option_case_term,
        def_decl "main" (Term.app (free_var "pick") (free_var "Option.none"))]

#[test]
def test_qualified_constructor_spelling_resolves_to_its_own_inductive : Bool :=
    // Resolving by bare name lands on the decoy's tag 2, which the two-arm
    // `Option` match cannot dispatch: the old code raised
    // `ce_case_index_out_of_bounds 2` here, not a wrong number.
    opt_value_num_is (lower_and_run (build_ctx qualified_none_test_decls) "main") 0

/// The same scope, with the qualifier DROPPED. A bare `none` has no owner
/// to read, so it keeps the old whole-scope scan -- and in this scope that
/// scan lands on the decoy. `core_eval` reports the out-of-bounds tag
/// instead of a value, which is exactly the failure a caller that spells
/// the constructor unqualified gets today. Pinning it keeps the fix's
/// scope honest: this changes what a QUALIFIED spelling means, nothing
/// else.
def bare_none_test_decls : List Decl :=
    [option_decl, decoy_decl, def_decl "pick" option_case_term,
        def_decl "main" (Term.app (free_var "pick") (free_var "none"))]

#[test]
def test_unqualified_constructor_spelling_keeps_the_bare_scan : Bool :=
    match lower_root (build_ctx bare_none_test_decls) (np1 "main") {
        Result.err _ => false,
        Result.ok pr => match pr {
            Pair.pair ir globals => eval_expecting_error ir globals,
        },
    }

/// `eval` the lowered `main`, reporting whether it errored. Split out so
/// the `globals` value is not named twice in the test's own body (the
/// affine rule, which this mote enforces at `error`).
def eval_expecting_error (ir : CoreIr) (globals : GlobalTable) : Bool :=
    match eval ir Env.env_nil globals basic_native_table (global_cache_new (global_table_len globals)) {
        Pair.pair r _ =>
            match r {
                Result.ok _ => false,
                Result.err _ => true,
            },
    }
