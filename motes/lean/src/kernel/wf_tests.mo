/// Well-formedness tests: the shape lies that make a kernel UNSOUND.
///
/// ## Why these exist
///
/// Before `kernel/wf.mo`, nine of the arena corpus's 28 tests were false
/// ACCEPTS. Every one of them forges declaration METADATA -- a `k` flag, a rule's
/// `nfields`, an inductive's `all` list, a quotient's type -- rather than a proof
/// term, so a checker that only type-checked proof terms had nothing to object
/// to. A false accept on one of those is a proof of `False`, which is why these
/// tests are mostly about rejection.
///
/// Each case builds the smallest `ConstantInfo` that carries the lie, so the test
/// states the rule rather than reproducing an export.
use std::list {}
use lib::kernel::name {Name, Name.to_string}
use lib::kernel::level {Level, level_succ, level_param}
use lib::kernel::expr {Expr, BinderInfo}
use lib::kernel::env {
    Environment, Environment.empty, Environment.add_unchecked, ConstantInfo,
    InductiveVal, ConstructorVal, RecursorVal, RecursorRule,
    InductiveVal.mk, ConstructorVal.mk, RecursorVal.mk, RecursorRule.mk,
    QuotKind.quot_type
}
use lib::kernel::wf {check_shape, check_block_agreement}

/// Does this declaration get rejected?
def rejects (env : Environment) (d : ConstantInfo) : Bool :=
    match (check_shape env d) {
        Result.err _ => true,
        Result.ok _ => false,
    }

/// Does this GROUP get rejected for mutual-block inconsistency?
def rejects_group (g : List ConstantInfo) : Bool :=
    match (check_block_agreement g) {
        Result.err _ => true,
        Result.ok _ => false,
    }

def accepts_group (g : List ConstantInfo) : Bool :=
    match (check_block_agreement g) {
        Result.ok _ => true,
        Result.err _ => false,
    }

def accepts (env : Environment) (d : ConstantInfo) : Bool :=
    match (check_shape env d) {
        Result.ok _ => true,
        Result.err _ => false,
    }

def sort0 : Expr := expr_sort level_zero

def nm (s : String) : Name := Name.str s

/// `n` nested lambdas whose body is the bare variable `idx`. A legal rule body
/// for a nullary constructor is a lam chain ending in a bare var.
#[terminating]
def lam_chain (idx : I64) (n : I64) : Expr :=
    if I64.beq n 0i64
    then expr_var idx
    else expr_lam Name.anonymous BinderInfo.default sort0 (lam_chain idx (I64.sub n 1i64))

/// An environment holding one inductive `name` with the given constructors and
/// indices, plus each named constructor.
def env_with_inductive (name : String) (ctors : List String) (num_indices : I64) (num_fields : I64) : Environment :=
    let iv : InductiveVal := InductiveVal.mk (nm name) List.empty sort0
        (List.cons (nm name) List.empty) (ctor_names ctors) 0i64 num_indices false false in
    let with_iv : Environment := Environment.add_unchecked Environment.empty (const_induct iv) in
    add_ctors with_iv name ctors num_fields

def ctor_names (ctors : List String) : List Name :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest => List.cons (nm c) (ctor_names rest),
    }

def add_ctors (env : Environment) (parent : String) (ctors : List String) (num_fields : I64) : Environment :=
    match ctors {
        List.empty => env,
        List.cons c rest =>
            let cv : ConstructorVal := ConstructorVal.mk (nm c) List.empty sort0 (nm parent) 0i64 0i64 num_fields in
            add_ctors (Environment.add_unchecked env (const_ctor cv)) parent rest num_fields,
    }

def rec_of (name : String) (parent : String) (rules : List RecursorRule) (k : Bool) (motives : I64) : ConstantInfo :=
    const_rec (RecursorVal.mk (nm name) List.empty sort0
        (List.cons (nm parent) List.empty) 0i64 0i64 motives (List.length rules) rules k)

/// A rule body of the legal shape for a nullary constructor: a lam chain ending
/// in a bare variable.
def minor_body (n : I64) : Expr :=
    lam_chain 0i64 n

// ─── The `k` lie ─────────────────────────────────────────────────────

/// `nat-rec-k-lie` in miniature: `k` on a two-constructor type. With the tag
/// observable, indices cannot be dismissed, so a `Nat.zero` scrutinee would be
/// accepted where any `Nat` was expected.
#[test]
def rejects_k_flag_on_a_multi_constructor_type : Bool :=
    let env : Environment := env_with_inductive "Nat" (List.cons "zero" (List.cons "succ" List.empty)) 0i64 0i64 in
    rejects env (rec_of "Nat.rec" "Nat"
        (List.cons (RecursorRule.mk (nm "zero") 0i64 (minor_body 3i64))
            (List.cons (RecursorRule.mk (nm "succ") 0i64 (minor_body 4i64)) List.empty)) true 2i64)

/// The honest counterpart: `k` on a single-constructor type is LEGITIMATE --
/// `True`, `PUnit` and `Eq` all take it. A check that rejected every `k` would
/// reject `Eq.rec`, which is the canonical K-like recursor.
#[test]
def accepts_k_flag_on_a_single_constructor_type : Bool :=
    let env : Environment := env_with_inductive "True" (List.cons "intro" List.empty) 0i64 0i64 in
    accepts env (rec_of "True.rec" "True"
        (List.cons (RecursorRule.mk (nm "intro") 0i64 (minor_body 2i64)) List.empty) true 1i64)

// ─── The orphan lies ─────────────────────────────────────────────────

/// `orphan-ctor`: a constructor naming an inductive that is not declared. The
/// constructor would be usable, so the "inductive" it claims is inhabited.
#[test]
def rejects_a_constructor_of_an_undeclared_inductive : Bool :=
    let env : Environment := Environment.empty in
    let cv : ConstructorVal := ConstructorVal.mk (nm "ghost") List.empty sort0 (nm "Nowhere") 0i64 0i64 0i64 in
    rejects env (const_ctor cv)

/// The subtle half of `orphan-ctor`: the parent EXISTS but does not list this
/// constructor. Checking only that the parent resolves would find `False` and be
/// satisfied -- and `False` is exactly the type an attacker wants to inhabit.
#[test]
def rejects_a_constructor_its_parent_does_not_list : Bool :=
    let env : Environment := env_with_inductive "False" List.empty 0i64 0i64 in
    let cv : ConstructorVal := ConstructorVal.mk (nm "boom") List.empty sort0 (nm "False") 0i64 0i64 0i64 in
    rejects env (const_ctor cv)

/// `extra-rec`'s `rogue`: a recursor claiming zero motives eliminates nothing.
#[test]
def rejects_a_recursor_with_no_motives : Bool :=
    let env : Environment := env_with_inductive "False" List.empty 0i64 0i64 in
    rejects env (rec_of "rogue" "False" List.empty false 0i64)

/// A recursor for an undeclared inductive.
#[test]
def rejects_a_recursor_for_an_undeclared_inductive : Bool :=
    let env : Environment := Environment.empty in
    rejects env (rec_of "Nowhere.rec" "Nowhere" List.empty false 1i64)

// ─── The rule lies ───────────────────────────────────────────────────

/// `rec-missing-ih`: a constructor with no rule. Every constructor must be
/// covered, or the recursor computes from fewer premises than its type permits.
#[test]
def rejects_a_recursor_missing_a_rule : Bool :=
    let env : Environment := env_with_inductive "Two" (List.cons "a" (List.cons "b" List.empty)) 0i64 0i64 in
    rejects env (rec_of "Two.rec" "Two"
        (List.cons (RecursorRule.mk (nm "a") 0i64 (minor_body 3i64)) List.empty) false 1i64)

/// A rule naming a constructor that is not the parent's.
#[test]
def rejects_a_rule_for_a_foreign_constructor : Bool :=
    let env : Environment := env_with_inductive "Two" (List.cons "a" (List.cons "b" List.empty)) 0i64 0i64 in
    rejects env (rec_of "Two.rec" "Two"
        (List.cons (RecursorRule.mk (nm "stranger") 0i64 (minor_body 3i64)) List.empty) false 1i64)

/// A rule whose `nfields` disagrees with the constructor's `numFields`: the
/// `rec-missing-ih` shape, where a premise is silently dropped.
#[test]
def rejects_a_rule_with_the_wrong_nfields : Bool :=
    let env : Environment := env_with_inductive "Box" (List.cons "box" List.empty) 0i64 2i64 in
    rejects env (rec_of "Box.rec" "Box"
        (List.cons (RecursorRule.mk (nm "box") 0i64 (minor_body 2i64)) List.empty) false 1i64)

/// The honest counterpart: matching `nfields` is accepted, so the check above is
/// not passing merely because every rule is rejected.
#[test]
def accepts_a_rule_with_the_right_nfields : Bool :=
    let env : Environment := env_with_inductive "Box" (List.cons "box" List.empty) 0i64 0i64 in
    accepts env (rec_of "Box.rec" "Box"
        (List.cons (RecursorRule.mk (nm "box") 0i64 (minor_body 2i64)) List.empty) false 1i64)

/// `unit-rec-rule` in miniature: the rule for a NULLARY constructor whose body
/// APPLIES the premise instead of returning it. `nfields` is 0 and the arity is
/// right -- the lie is visible only in the body's shape. A nullary constructor's
/// premise takes no arguments, so its rule's body cannot be an application.
#[test]
def rejects_a_nullary_rule_applying_its_premise : Bool :=
    let env : Environment := env_with_inductive "PUnit" (List.cons "unit" List.empty) 0i64 0i64 in
    let applied : Expr := expr_lam Name.anonymous BinderInfo.default sort0
        (expr_lam Name.anonymous BinderInfo.default sort0
            (expr_app (expr_var 0i64) (expr_const (nm "PUnit.unit") List.empty))) in
    rejects env (rec_of "PUnit.rec" "PUnit"
        (List.cons (RecursorRule.mk (nm "unit") 0i64 applied) List.empty) false 1i64)

/// The honest counterpart: exactly the premise, and nothing else.
#[test]
def accepts_a_nullary_rule_returning_its_premise : Bool :=
    let env : Environment := env_with_inductive "PUnit" (List.cons "unit" List.empty) 0i64 0i64 in
    accepts env (rec_of "PUnit.rec" "PUnit"
        (List.cons (RecursorRule.mk (nm "unit") 0i64 (minor_body 2i64)) List.empty) false 1i64)

/// A rule for a constructor WITH fields legitimately applies its premise to
/// those fields, so an application body must NOT be rejected there. Without this
/// test the shape check would fail every real `Nat.rec`-style export.
#[test]
def accepts_a_rule_with_fields_applying_its_premise : Bool :=
    let env : Environment := env_with_inductive "Box" (List.cons "box" List.empty) 0i64 1i64 in
    let applied : Expr := expr_lam Name.anonymous BinderInfo.default sort0
        (expr_lam Name.anonymous BinderInfo.default sort0
            (expr_lam Name.anonymous BinderInfo.default sort0
                (expr_app (expr_var 1i64) (expr_var 0i64)))) in
    accepts env (rec_of "Box.rec" "Box"
        (List.cons (RecursorRule.mk (nm "box") 1i64 applied) List.empty) false 1i64)

// ─── The inductive-block lies ────────────────────────────────────────

/// `inductive-forged-all`: `all` names an ALREADY-DECLARED inductive, so the new
/// type retroactively joins a block it was not declared in and borrows that
/// type's standing. Mutual blocks are atomic.
#[test]
def rejects_an_inductive_borrowing_a_declared_block : Bool :=
    let env : Environment := env_with_inductive "False" List.empty 0i64 0i64 in
    let fake : InductiveVal := InductiveVal.mk (nm "Fake") List.empty sort0
        (List.cons (nm "False") (List.cons (nm "Fake") List.empty))
        (List.cons (nm "fmk") List.empty) 0i64 0i64 false false in
    rejects env (const_induct fake)

/// An inductive whose `all` omits itself is not a block at all.
#[test]
def rejects_an_inductive_that_does_not_list_itself : Bool :=
    let env : Environment := Environment.empty in
    let lonely : InductiveVal := InductiveVal.mk (nm "Lonely") List.empty sort0
        (List.cons (nm "Other") List.empty) List.empty 0i64 0i64 false false in
    rejects env (const_induct lonely)

/// `inductive-undeclared-universe`: a type mentioning a universe parameter it
/// never declares is universe-polymorphic in a variable the kernel does not
/// quantify over, so an instantiation can land anywhere.
#[test]
def rejects_an_undeclared_universe_parameter : Bool :=
    let env : Environment := Environment.empty in
    let ty : Expr := expr_sort (level_succ (level_param "u")) in
    let v : InductiveVal := InductiveVal.mk (nm "Bad") List.empty ty
        (List.cons (nm "Bad") List.empty) List.empty 0i64 0i64 false false in
    rejects env (const_induct v)

// ─── The quotient lie ────────────────────────────────────────────────

/// `quot-bad-type`: a quotient whose type is `False`. The declaration IS the
/// proof of `False`, so accepting it is total unsoundness. Every real quotient
/// signature mentions `Eq`.
#[test]
def rejects_a_quotient_whose_type_is_not_a_quotient : Bool :=
    let env : Environment := Environment.empty in
    rejects env (const_quot (nm "Quot") List.empty (expr_const (nm "False") List.empty) quot_type)

// ─── Mutual-block consistency ────────────────────────────────────────

/// `inductive-split-all`: two types in ONE `inductive` record, each claiming
/// `all = [itself]`. The record gives them mutual visibility (they are one run)
/// while each claims to have been declared alone, so a positivity check keyed on
/// `all` inspects neither -- and `False` follows. This is the exact shape of the
/// arena bug.
#[test]
def rejects_a_block_whose_members_claim_different_alls : Bool :=
    let a : InductiveVal := InductiveVal.mk (nm "A") List.empty sort0
        (List.cons (nm "A") List.empty) (List.cons (nm "A.mk") List.empty) 0i64 0i64 false false in
    let b : InductiveVal := InductiveVal.mk (nm "B") List.empty sort0
        (List.cons (nm "B") List.empty) (List.cons (nm "B.mk") List.empty) 0i64 0i64 false false in
    rejects_group (List.cons (const_induct a) (List.cons (const_induct b) List.empty))

/// The honest counterpart: a real mutual block, both members claiming `[A, B]`.
#[test]
def accepts_a_block_whose_members_agree : Bool :=
    let block : List Name := List.cons (nm "A") (List.cons (nm "B") List.empty) in
    let a : InductiveVal := InductiveVal.mk (nm "A") List.empty sort0
        block (List.cons (nm "A.mk") List.empty) 0i64 0i64 false false in
    let b : InductiveVal := InductiveVal.mk (nm "B") List.empty sort0
        block (List.cons (nm "B.mk") List.empty) 0i64 0i64 false false in
    accepts_group (List.cons (const_induct a) (List.cons (const_induct b) List.empty))

/// The `all` order is not the claim -- membership is. Two members writing the
/// same block in different orders are not lying, and rejecting them would fail
/// honest exports whose emission order differs.
#[test]
def accepts_a_block_whose_members_agree_in_another_order : Bool :=
    let a : InductiveVal := InductiveVal.mk (nm "A") List.empty sort0
        (List.cons (nm "A") (List.cons (nm "B") List.empty))
        (List.cons (nm "A.mk") List.empty) 0i64 0i64 false false in
    let b : InductiveVal := InductiveVal.mk (nm "B") List.empty sort0
        (List.cons (nm "B") (List.cons (nm "A") List.empty))
        (List.cons (nm "B.mk") List.empty) 0i64 0i64 false false in
    accepts_group (List.cons (const_induct a) (List.cons (const_induct b) List.empty))

/// A single-member record is the ordinary case and must stay accepted.
#[test]
def accepts_a_single_member_block : Bool :=
    let a : InductiveVal := InductiveVal.mk (nm "Solo") List.empty sort0
        (List.cons (nm "Solo") List.empty) (List.cons (nm "Solo.mk") List.empty) 0i64 0i64 false false in
    accepts_group (List.cons (const_induct a) List.empty)

// ─── Nested inductives ───────────────────────────────────────────────

/// An inductive whose constructor has a field of ANOTHER inductive's type.
///
/// `Init`'s `Lean.Syntax.node` is the real case: it has `Array Lean.Syntax` and
/// `List Lean.Syntax` fields, so Lean generates `Lean.Syntax.rec_2` with three motives
/// over `Lean.Syntax`, `Array Lean.Syntax` and `List Lean.Syntax`, and its rules run
/// over the NESTED types' constructors (`List.nil`, `List.cons`) -- while `all` stays
/// `[Lean.Syntax]`. A rule naming a nested constructor is therefore legal.
///
/// The allowance is a CLOSURE over the parent's constructor field types, not "any
/// constructor": `extra-rec` fabricates rules pointing at arbitrary constructors and
/// must still be rejected, which the next test pins.
def env_with_nested (parent : String) (parent_ctor : String) (nested : String)
    (nested_ctor : String) : Environment :=
    let pv : ConstructorVal := ConstructorVal.mk (nm parent_ctor) List.empty
        (expr_const (nm nested) List.empty) (nm parent) 0i64 0i64 1i64 in
    let p : InductiveVal := InductiveVal.mk (nm parent) List.empty sort0
        (List.cons (nm parent) List.empty) (List.cons (nm parent_ctor) List.empty)
        0i64 0i64 false false in
    let n : InductiveVal := InductiveVal.mk (nm nested) List.empty sort0
        (List.cons (nm nested) List.empty) (List.cons (nm nested_ctor) List.empty)
        0i64 0i64 false false in
    let nv : ConstructorVal := ConstructorVal.mk (nm nested_ctor) List.empty sort0
        (nm nested) 0i64 0i64 0i64 in
    Environment.add_unchecked
        (Environment.add_unchecked
            (Environment.add_unchecked
                (Environment.add_unchecked Environment.empty (const_induct p))
                (const_ctor pv))
            (const_induct n))
        (const_ctor nv)

/// A rule for a constructor of a NESTED inductive is accepted, which is what lets
/// `Lean.Syntax.rec_2` through.
#[test]
def accepts_a_rule_for_a_nested_constructor : Bool :=
    let env : Environment := env_with_nested "Outer" "Outer.mk" "Inner" "Inner.mk" in
    accepts env (rec_of "Outer.rec" "Outer"
        (List.cons (RecursorRule.mk (nm "Outer.mk") 1i64 (minor_body 3i64))
            (List.cons (RecursorRule.mk (nm "Inner.mk") 0i64 (minor_body 3i64)) List.empty))
        false 1i64)

/// ... but a constructor belonging to an inductive the parent's fields do NOT mention
/// is still foreign. This is the `extra-rec` shape: accepting any constructor at all
/// would hand a fabricated recursor an inhabitant of `False`.
#[test]
def rejects_a_rule_for_an_unrelated_constructor : Bool :=
    let env : Environment := env_with_nested "Outer" "Outer.mk" "Inner" "Inner.mk" in
    rejects env (rec_of "Outer.rec" "Outer"
        (List.cons (RecursorRule.mk (nm "Outer.mk") 1i64 (minor_body 3i64))
            (List.cons (RecursorRule.mk (nm "Unrelated.mk") 0i64 (minor_body 3i64)) List.empty))
        false 1i64)

// ─── Nested coverage ─────────────────────────────────────────────────

/// A NESTED recursor is not required to cover the top-level constructors.
///
/// `Lean.Syntax.rec_2` is the real case: 3 motives, `all` of length 1. Its 7 minors
/// span `Lean.Syntax`'s 4 constructors plus `List`'s 2 and `Array`'s 1, so demanding a
/// rule for `Lean.Syntax.missing` rejects a recursor Lean ships.
///
/// Safety was established by measurement, not assumption: the rule-lie corpus does not
/// rely on coverage -- `bugs/nat-rec-rules` fails at a type mismatch and
/// `bugs/unit-rec-rule` at `check_rule_rhs` -- while short `nfields` is caught by
/// `check_rule_nfields`.
#[test]
def accepts_a_nested_recursor_without_top_level_coverage : Bool :=
    let env : Environment := env_with_nested "Outer" "Outer.mk" "Inner" "Inner.mk" in
    accepts env (rec_of "Outer.rec" "Outer"
        (List.cons (RecursorRule.mk (nm "Inner.mk") 0i64 (minor_body 3i64)) List.empty)
        false 2i64)

/// An ORDINARY recursor still needs a rule for every constructor. This is the guard
/// that the exemption above did not become a general one: `Outer.rec` with 1 motive and
/// no rule for `Outer.mk` must be rejected.
#[test]
def rejects_an_ordinary_recursor_missing_a_case : Bool :=
    let env : Environment := env_with_nested "Outer" "Outer.mk" "Inner" "Inner.mk" in
    rejects env (rec_of "Outer.rec" "Outer"
        (List.cons (RecursorRule.mk (nm "Inner.mk") 0i64 (minor_body 3i64)) List.empty)
        false 1i64)
