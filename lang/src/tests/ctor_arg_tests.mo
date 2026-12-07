// The constructor-argument hole. The ARITY half is now FIXED (2026-12-03,
// commit 7a603d21); the FIELD-TYPE half is still open, and the tests for it
// below still assert current behaviour.
//
// A constructor application written in source is checked as an ordinary
// variable application: nothing compares its arguments against the
// constructor's declared field types.
// `type_check_con` -- which owns exactly that checking, via
// `check_con_args_against_params` -- never runs, because the parser builds no
// `Term.con` for a constructor reference (only the struct-literal and
// struct-update desugarers do). Proven by instrumenting
// `check_con_args_against_params` to error unconditionally and rebuilding the
// self-hosted compiler: every case below still checked clean, and the probe
// string was present in the binary.
//
// See plans/implementations/2026-12-03-constructor-arguments-are-never-type-checked.md.
//
// WHY THESE ASSERT THE BUG RATHER THAN THE FIX. There is no `#[ignore]` in this
// language, so a `#[test]` that fails fails `monad test lang` and the whole
// sweep with it. So each case asserts what the checker DOES today, and carries
// a `FIXME` naming the assertion it must become. The day the fix lands, these
// tests go RED -- which is the signal to invert them, not a regression to
// silence. That is the most a green-tree gate can do for a bug that is not yet
// fixed.
//
// WHAT THEY DELIBERATELY AVOID: an earlier draft used `Type`/`Prop` as the
// WRONG argument's type. The real checker rejects those for an unrelated
// reason ("not a type: Type"), so such a test would have passed for the wrong
// reason and proved nothing. Every case here was cross-checked with
// `monad check` on a real file first.
use lang::types {Decl, Def, Identifier, LocalScope, ModulePath, Scope, ScopeData, Term}
use lib::module {elaborate_module_decls, locals_with_def_typevars, parse_all_decls}
use parsec::core {fail, success, Text}
use lib::scope {build_scope_from_decls}
use lib::typecheck::infer {empty_local_types, empty_locals, type_check}

def make_scope (path : ModulePath) (sd : ScopeData) : Scope :=
    { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false }

def is_hole (t : Term) : Bool := match t { Term.hole => true, _ => false }

def typecheck_def (df : Def) (scope : Scope) : Bool :=
    match df {
        Def.mk {name := _n, typ, term := body, constraints := _c, attrs := _a, vis := _v, ..} =>
            if is_hole body then true
            else match type_check body typ scope empty_local_types (locals_with_def_typevars typ body scope empty_locals) {
                ok _ => true,
                err _ => false,
            }
    }

def typecheck_all (ds : List Decl) (scope : Scope) : Bool :=
    match ds {
        List.empty => true,
        List.cons d rest => match d {
            Decl.def_d df => if typecheck_def df scope then typecheck_all rest scope else false,
            _ => typecheck_all rest scope,
        },
    }

/// Whether the source type-checks clean -- prelude-free, so `Type` and `Prop`
/// are the only named types available (`add_builtins`).
def typecheck_source (source : String) : Bool :=
    match parse_all_decls (Text.of_string source) {
        success _ decl_list =>
            let path := ModulePath.mk (List.cons (Identifier.id "synthetic") List.empty) in
            let sd := build_scope_from_decls path decl_list in
            let scope := make_scope path sd in
            match elaborate_module_decls scope decl_list empty_locals {
                Result.err _ => false,
                Result.ok elaborated => typecheck_all elaborated scope,
            },
        fail _ => false
    }

// ── ARITY ──────────────────────────────────────────────────────────────
//
// `W.w` takes ONE argument; `W.w p q` is an arity error.
// Cross-checked against real source:
//   `def arity_wrong (p : String) (q : String) : W String := W.w p q`
// `monad check` reports 0 errors on it today.

// FIXED (2026-12-03, commit 7a603d21): a SURPLUS argument is now rejected, so
// the assertion is inverted from the one this test carried while the bug was
// live (`typecheck_source ...`, which expected acceptance).
#[test]
def test_ctor_too_many_args_is_rejected : Bool :=
    not (typecheck_source "type W A { w (a : A) }\ndef f (p : Prop) (q : Prop) : W Prop := W.w p q")

// A nullary constructor takes none: `C.red 1` is surplus too.
#[test]
def test_nullary_ctor_with_an_arg_is_rejected : Bool :=
    not (typecheck_source "type C { red, blue }\ndef f (p : Prop) : C := C.red p")

// PARTIAL APPLICATION must keep working -- `W.w` used as a function, and an
// explicit implicit param (`Eq.refl`). These are the cases that made earlier
// attempts break `init`.
#[test]
def test_ctor_partial_application_is_accepted : Bool :=
    typecheck_source "type W A { w (a : A) }\ndef f : Prop -> W Prop := W.w"

// The control: right arity is accepted. This one must KEEP passing after the
// fix -- it is what proves the test above is not passing because everything
// is accepted.
#[test]
def test_ctor_right_arity_is_accepted : Bool :=
    typecheck_source "type W A { w (a : A) }\ndef f (p : Prop) : W Prop := W.w p"

// ── FIELD TYPE ORDER ───────────────────────────────────────────────────
//
// `D.d`'s first field is `A`, its second `B`. At `D Prop Type` the arguments
// must be `Prop` then `Type`, so passing them SWAPPED is a type error.

// FIXME(constructor-field-types): must become `not (typecheck_source ...)`.
// Today swapping the arguments is ACCEPTED.
#[test]
def test_ctor_args_swapped_is_currently_accepted : Bool :=
    typecheck_source "type D A B { d (a : A) (b : B) }\ndef f (p : Prop) (q : Type) : D Prop Type := D.d q p"

// The control: in declared order it is accepted, and must stay so.
#[test]
def test_ctor_args_in_order_is_accepted : Bool :=
    typecheck_source "type D A B { d (a : A) (b : B) }\ndef f (p : Prop) (q : Type) : D Prop Type := D.d p q"

// ── POSITIONAL, CONCRETE FIELD TYPES ───────────────────────────────────
//
// Closed separately from the cases above, and NARROWER than them: the fix
// fires only when the argument is a bare LITERAL (whose `type_check` returns
// its own type and defers the comparison) AND the field wants a different
// BUILT-IN SCALAR. That is the memory-safety case -- a `String` pointer stored
// where an `I64` is loaded -- and it does not need to solve the parameterized
// case to be closed.
//
// The `D Prop Type` swap above is still ACCEPTED and still asserts the bug:
// its fields name the inductive's own type parameters, so `bindings` is empty
// and the probe declines rather than guess.

#[test]
def test_ctor_positional_string_for_i64_is_rejected : Bool :=
    Bool.not (typecheck_source "type T { t (a : I64) (b : I64) }\ndef f : T := t \"str\" 99")

#[test]
def test_ctor_positional_i64_for_string_is_rejected : Bool :=
    Bool.not (typecheck_source "type T { t (a : String) }\ndef f : T := t 7")

#[test]
def test_ctor_positional_bool_for_i64_is_rejected : Bool :=
    Bool.not (typecheck_source "type T { t (a : I64) }\ndef f : T := t true")

// The control: right types keep working, including a multi-field call where
// only one argument is a literal.
#[test]
def test_ctor_positional_right_scalars_are_accepted : Bool :=
    typecheck_source "type T { t (a : I64) (b : String) }\ndef f : T := t 99 \"str\""

// A non-literal argument is untouched by this check: its own `type_check`
// already reports a mismatch, and comparing heads here was measured to reject
// correct generic code.
#[test]
def test_ctor_positional_variable_argument_still_accepted : Bool :=
    typecheck_source "type T { t (a : I64) }\ndef f (n : I64) : T := t n"
