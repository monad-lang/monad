// What type does `type_check` assign a bare constructor reference? This
// pins the measurement that localises
// plans/implementations/2026-12-03-constructor-arguments-are-never-type-checked.md,
// and it runs as a `monad test` rather than an 8-minute self-hosted build --
// which is the whole reason it exists.
//
// THE FINDING IT PINS: `type_check` adopts the expectation for a QUALIFIED
// constructor reference. With `def bare : Colour := Colour.red` it answers
// `Colour` (correct), but with `def bad : I64 := Colour.red` it answers
// `I64` -- the DECLARED type, not the constructor's. That is why every
// downstream comparison passes: `body_type_error` unifies `I64` against
// `I64`, and there is nothing left to disagree with.
//
// WHAT IT RULES OUT for the fix: `check_con_args_against_params`,
// `type_check_free_var_con`'s outer shape, and `type_check_var` are not
// where the expectation is adopted. The adoption happens inside
// `type_check_free_var`'s `ok sd` arm, whose `con_ref_result_type` answers
// `expected_type` verbatim whenever the written qualifier does not name a
// PARAMETERIZED inductive.
//
// THE REASON NO FIX HAS LANDED YET is recorded in the plan: unifying the
// recovered constructor type against the expectation at that site works for
// NULLARY constructors (`Colour.red`) but breaks parameterized ones
// (`Nat.succ`, `Eq.refl`, which are referenced partially applied), and the
// two guards tried for that -- `constructor_has_fields` and `is_value_typ` --
// each left wrong errors in `init/src/tests.mo`. Whoever fixes this should
// start from the nullary/fielded distinction, not from the call path.
//
// These tests assert the CURRENT behaviour so the sweep stays green; the
// `bad` case is the bug, and the FIXME says what it must become.
use lang::types {Decl, Def, Identifier, LocalScope, ModulePath, Scope, ScopeData, Term, show_name_path}
use lib::module {elaborate_module_decls, parse_all_decls}
use parsec::core {fail, success, Text}
use lib::scope {build_scope_from_decls}
use lib::typecheck::infer {empty_local_types, empty_locals, type_check}
use lib::pretty {show_term}

def make_scope (path : ModulePath) (sd : ScopeData) : Scope :=
    { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false }

def is_hole (t : Term) : Bool := match t { Term.hole => true, _ => false }

/// The type `type_check` answers for def `which`'s body, as text.
/// `Option.none` when the def is absent, its body is a hole, or the check
/// itself fails.
def body_type_text (source : String) (which : String) : Option String :=
    match parse_all_decls (Text.of_string source) {
        fail _ => Option.none,
        success _ decl_list =>
            let path := ModulePath.mk (List.cons (Identifier.id "synthetic") List.empty) in
            let sd := build_scope_from_decls path decl_list in
            let scope := make_scope path sd in
            match elaborate_module_decls scope decl_list empty_locals {
                Result.err _ => Option.none,
                Result.ok elaborated => find_def elaborated scope which,
            },
    }

def find_def (ds : List Decl) (scope : Scope) (which : String) : Option String :=
    match ds {
        List.empty => Option.none,
        List.cons d rest => match d {
            Decl.def_d df => match df {
                Def.mk {name, typ, term := body, ..} =>
                    if String.beq (show_name_path name) which
                    then report body typ scope
                    else find_def rest scope which,
            },
            _ => find_def rest scope which,
        },
    }

def report (body : Term) (typ : Term) (scope : Scope) : Option String :=
    if is_hole body then Option.none
    else match type_check body typ scope empty_local_types empty_locals {
        Result.err _ => Option.none,
        Result.ok tt => Option.some (show_term tt.typ),
    }

/// The CORRECT expectation: `type_check` answers the constructor's own type.
#[test]
def test_con_ref_keeps_its_own_type : Bool :=
    match body_type_text "type Colour { red, blue }\ndef bare : Colour := Colour.red\n" "bare" {
        Option.none => false,
        Option.some t => String.beq t "Colour",
    }

// FIXME(constructor-ref-type): must become `String.beq t "Colour"`.
// Today `type_check` answers `I64` -- the DECLARED type -- which is the
// bug: the constructor's identity is discarded before anything compares.
#[test]
def test_con_ref_currently_adopts_the_expectation : Bool :=
    match body_type_text "type Colour { red, blue }\ndef bad : I64 := Colour.red\n" "bad" {
        Option.none => false,
        Option.some t => String.beq t "I64",
    }

/// A control: a bare (opened) constructor is already handled correctly,
/// which is what shows the defect is specific to the QUALIFIED spelling.
#[test]
def test_bare_ctor_adopts_nothing : Bool :=
    match body_type_text "type Colour { red, blue }\nopen Colour {red}\ndef b : Colour := red\n" "b" {
        Option.none => false,
        Option.some t => String.beq t "Colour",
    }
