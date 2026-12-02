// Pins for `lang/src/typecheck/proof.mo`: the constructor-walk decision.
//
// The scope comes from real parsed source (`try_parse_decls` +
// `build_scope_from_decls`, as `ctor_refine_tests.mo` does), with a LOCAL
// `Nat`/`Lt`/`Fits` so the pins do not depend on the prelude. `Nat.zero`/
// `Nat.succ` keep the names `nat_literal_term`/`nat_value_of` recognize.
use std::list {}
use lang::types {
    DebugName, Identifier, LocalScope, ModulePath, Scope, ScopeData, Term, sentinel,
}
use lib::module {try_parse_decls}
use lib::scope {build_scope_from_decls}
use parsec::core {Text}
use lib::typecheck::proof {ProofResult, is_proof_domain, prove}
use lib::typecheck::nat_literal {nat_literal_term}

def proof_search_test_path : ModulePath := ModulePath.mk (List.cons (Identifier.id "proof_search_tests") List.empty)

def source : String :=
    "type Nat { zero, succ (n : Nat) }\n"
        ++ "type Lt (a : Nat) (b : Nat) : Prop {\n"
        ++ "    lt_zero (b : Nat) : Lt Nat.zero (Nat.succ b),\n"
        ++ "    lt_succ (a : Nat) (b : Nat) (p : Lt a b) : Lt (Nat.succ a) (Nat.succ b)\n"
        ++ "}\n"
        ++ "def Fits (i : Nat) (n : Nat) : Prop := Lt i n\n"
        ++ "type P { p_mk }\n"
        ++ "type Spin (n : Nat) : Prop { spin_mk (p : Spin Nat.zero) : Spin Nat.zero }\n"

def scope_ : Scope :=
    let sd : ScopeData :=
        match try_parse_decls (Text.of_string source) {
            Option.some decl_list => build_scope_from_decls proof_search_test_path decl_list,
            Option.none => build_scope_from_decls proof_search_test_path List.empty,
        } in
    {
        module_id := proof_search_test_path,
        scope := sd,
        parent := Option.none,
        elaboration_pass := false,
    }

def no_locals : LocalScope := { vars := List.empty, parent := Option.none }

def named (name : String) : Term := Term.var sentinel (DebugName.named (Identifier.id name))

def app2 (f : Term) (a : Term) (b : Term) : Term := Term.app (Term.app f a) b

/// `Lt a b` over numeral chains.
def lt_of (a : I64) (b : I64) : Term := app2 (named "Lt") (nat_literal_term a) (nat_literal_term b)

/// `Lt a (Nat.succ n)` with `n` a free caller-side name.
def lt_succ_free (a : I64) (n : String) : Term :=
    app2 (named "Lt") (nat_literal_term a) (Term.app (named "Nat.succ") (named n))

/// `Fits a b` over numeral chains.
def fits_of (a : I64) (b : I64) : Term := app2 (named "Fits") (nat_literal_term a) (nat_literal_term b)

def is_proved (goal : Term) (fuel : I64) : Bool :=
    match prove goal fuel scope_ no_locals {
        ProofResult.proved => true,
        _ => false,
    }

def is_refuted (goal : Term) (fuel : I64) : Bool :=
    match prove goal fuel scope_ no_locals {
        ProofResult.refuted => true,
        _ => false,
    }

// --- The chain exists ---------------------------------------------------------

#[test]
def test_zero_less_than_one_is_proved : Bool :=
    is_proved (lt_of 0 1) 64

#[test]
def test_two_less_than_four_is_proved : Bool :=
    is_proved (lt_of 2 4) 64

/// A symbolic bound: `Lt 0 (Nat.succ n)` is `lt_zero n` for ANY `n`.
#[test]
def test_zero_less_than_a_successor_name_is_proved : Bool :=
    is_proved (lt_succ_free 0 "n") 64

/// A 30-deep chain decides within the budget `discharge_one` sizes from
/// the goal (`16 + 4 * max_nat_arg`, so 140 for `Lt 30 31`), i.e. one
/// `lt_succ` per unit plus the constructors tried at each level. (The
/// real Slice path at this size hits a PRE-EXISTING large-Nat-literal
/// checker cost unrelated to this decision; see
/// `plans/type-system/view-types.md`, 2026-12-02.)
#[test]
def test_thirty_less_than_thirty_one_is_proved : Bool :=
    is_proved (lt_of 30 31) 140

#[test]
def test_thirty_less_than_thirty_is_refuted : Bool :=
    is_refuted (lt_of 30 30) 136

// --- The chain does not exist -------------------------------------------------

#[test]
def test_three_less_than_three_is_refuted : Bool :=
    is_refuted (lt_of 3 3) 64

#[test]
def test_zero_less_than_zero_is_refuted : Bool :=
    is_refuted (lt_of 0 0) 64

#[test]
def test_three_less_than_two_is_refuted : Bool :=
    is_refuted (lt_of 3 2) 64

// --- Not decidable ------------------------------------------------------------

/// A bare free name as the BOUND is not a constructor spine, so no arm
/// matches: the walk cannot commit either way.
#[test]
def test_an_abstract_bound_is_not_proved : Bool :=
    match prove (app2 (named "Lt") (nat_literal_term 0) (named "n")) 64 scope_ no_locals {
        ProofResult.proved => false,
        _ => true,
    }

/// A cyclic proof family (`spin_mk : Spin 0` needs `Spin 0`) burns the
/// budget instead of diverging.
#[test]
def test_a_cyclic_family_fails_closed : Bool :=
    match prove (Term.app (named "Spin") (nat_literal_term 0)) 32 scope_ no_locals {
        ProofResult.proved => false,
        _ => true,
    }

// --- The prefilter ------------------------------------------------------------

#[test]
def test_an_indexed_proposition_is_a_proof_domain : Bool :=
    is_proof_domain (lt_of 1 3) scope_

#[test]
def test_its_def_alias_is_a_proof_domain : Bool :=
    is_proof_domain (fits_of 1 3) scope_

/// `Nat` is indexed-shaped only if some constructor fixed it; it has none,
/// and it is Type-sorted besides.
#[test]
def test_a_plain_inductive_is_not_a_proof_domain : Bool :=
    Bool.not (is_proof_domain (named "Nat") scope_)

/// An unindexed proposition has no constructor an index could select.
#[test]
def test_an_unindexed_proposition_is_not_a_proof_domain : Bool :=
    Bool.not (is_proof_domain (named "P") scope_)

#[test]
def test_a_free_variable_is_not_a_proof_domain : Bool :=
    Bool.not (is_proof_domain (named "not_a_type") scope_)
