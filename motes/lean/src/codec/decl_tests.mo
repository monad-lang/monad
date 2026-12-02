/// Tests for the declaration codec.
///
/// The property is the same one `sexpr_tests.mo` asserts, one level up: decode a
/// declaration from text, encode it back, and the two renderings must be
/// identical. That catches a reader and writer that agree only because they are
/// wrong in the same place -- which is exactly the failure a kernel would
/// otherwise report as a disagreement with Lean.
use lib::codec::sexpr {Sexpr, SexprError, parse_all, SexprError.to_string, Sexpr.to_string}
use lib::codec::decl {
    DeclError, decode_decl, encode_decl, DeclError.to_string
}
use lib::kernel::expr {Expr, Literal, BinderInfo}
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::env {
    ConstantInfo, ReducibilityHints, QuotKind, Environment, ConstantInfo.name_of
}
use std::list {}

/// Round-trip one declaration's text.
def round_trip (source : String) : Bool :=
    match parse_all source {
        Result.err _ => false,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some form => round_trip_form form source,
            },
    }

def round_trip_form (form : Sexpr) (source : String) : Bool :=
    match decode_decl form {
        Result.err _ => false,
        Result.ok d => String.beq source (Sexpr.to_string (encode_decl d)),
    }

// ─── Terms ───────────────────────────────────────────────────────────

#[test]
def round_trips_a_sort : Bool :=
    round_trip "(axiom Nat () (sort 0))"

#[test]
def round_trips_a_constant_application : Bool :=
    round_trip "(axiom x () (app (const List (0)) (sort 0)))"

#[test]
def round_trips_a_lambda : Bool :=
    round_trip "(axiom x () (lam (x default) (sort 0) (var 0)))"

#[test]
def round_trips_a_forall : Bool :=
    round_trip "(axiom x () (forall (a implicit) (sort 0) (sort (succ 0))))"

#[test]
def round_trips_a_let : Bool :=
    round_trip "(axiom x () (let x (sort 0) (sort 0) (var 0)))"

#[test]
def round_trips_a_nat_literal : Bool :=
    round_trip "(axiom x () (lit nat \"7\"))"

#[test]
def round_trips_a_projection : Bool :=
    round_trip "(axiom x () (proj Pair 0 (var 0)))"

#[test]
def round_trips_a_max_level : Bool :=
    round_trip "(axiom x () (sort (max 0 (succ 0))))"

#[test]
def round_trips_an_imax_level : Bool :=
    round_trip "(axiom x () (sort (imax (succ 0) (succ 0))))"

// ─── Declaration kinds ───────────────────────────────────────────────

#[test]
def round_trips_a_definition : Bool :=
    round_trip "(def plus () (sort (succ 0)) (lit nat \"0\") (regular 2))"

#[test]
def decodes_an_opaque_definition : Bool :=
    round_trip "(opaque x () (sort 0) (sort 0))"

#[test]
def round_trips_a_theorem : Bool :=
    round_trip "(thm t () (sort 0) (sort 0))"

#[test]
def round_trips_a_quotient : Bool :=
    round_trip "(quot Quot.mk () (sort 0) ctor)"

#[test]
def round_trips_an_inductive : Bool :=
    round_trip "(induct Nat () 0 0 false false (Nat) (Nat.zero) (sort (succ 0)))"

#[test]
def round_trips_a_constructor : Bool :=
    round_trip "(ctor Nat.zero () Nat 0 0 0 (const Nat ()))"

#[test]
def round_trips_a_recursor : Bool :=
    round_trip "(rec Nat.rec () 0 0 1 2 false (Nat) ((rule Nat.zero 0 (var 0))) (sort (succ 0)))"

// ─── Rejections ──────────────────────────────────────────────────────

/// A metavariable must be REJECTED, not silently accepted: the kernel runs
/// after elaboration, so an `mvar` reaching it is an exporter bug, and
/// inventing a type for one would make the kernel agree with a broken exporter.
#[test]
def rejects_a_metavariable : Bool :=
    match parse_all "(axiom x () (mvar 1))" {
        Result.err _ => true,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some form =>
                    match decode_decl form {
                        Result.err _ => true,
                        Result.ok _ => false,
                    },
            },
    }

/// Metadata is IGNORED, not rejected: a real export is full of it, and rejecting
/// it would fail on every declaration. It therefore cannot round-trip -- the
/// encoded form is the UNWRAPPED term -- which is the assertion.
#[test]
def ignores_metadata : Bool :=
    match parse_all "(axiom x () (mdata (span 1 2) (sort 0)))" {
        Result.err _ => false,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some form =>
                    match decode_decl form {
                        Result.err _ => false,
                        Result.ok d =>
                            String.beq "(axiom x () (sort 0))" (Sexpr.to_string (encode_decl d)),
                    },
            },
    }

#[test]
def rejects_an_unknown_declaration_kind : Bool :=
    match parse_all "(bogus x () (sort 0))" {
        Result.err _ => true,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some form =>
                    match decode_decl form {
                        Result.err _ => true,
                        Result.ok _ => false,
                    },
            },
    }
