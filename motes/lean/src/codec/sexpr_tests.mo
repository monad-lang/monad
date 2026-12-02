/// Tests for the s-expression reader and writer.
///
/// The property that matters is ROUND TRIP: `parse_all (to_string s)` must give
/// back `s`, for every shape the exporter can emit. A writer that loses a
/// quoting case and a reader that accepts it are both silent -- the failure
/// shows up as a kernel disagreement on a real declaration, which is the most
/// expensive place to find it.
///
/// The tests return `Bool` (which is what `monad test` treats as pass/fail for
/// a pure test), avoid a constructor pattern nested inside another (Monad
/// rejects that), and reach into lists with `List.get`, which is total.
use lib::codec::sexpr {
    Sexpr, SexprError, parse_all, SexprError.to_string, Sexpr.to_string
}

use std::list {}

// ─── Reader ──────────────────────────────────────────────────────────

#[test]
def parses_a_bare_atom : Bool :=
    match parse_all "Sort" {
        Result.err _ => false,
        Result.ok forms => I64.beq (List.length forms) 1i64,
    }

#[test]
def parses_a_list_of_three : Bool :=
    match parse_all "(a b c)" {
        Result.err _ => false,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some one => String.beq (Sexpr.to_string one) "(a b c)",
            },
    }

#[test]
def skips_comments_and_commas : Bool :=
    match parse_all "; a comment\n(a, b) ; trailing" {
        Result.err _ => false,
        Result.ok forms => I64.beq (List.length forms) 1i64,
    }

#[test]
def keeps_an_empty_quoted_atom : Bool :=
    match parse_all "(\"\")" {
        Result.err _ => false,
        Result.ok forms => I64.beq (List.length forms) 1i64,
    }

#[test]
def reports_an_unterminated_list : Bool :=
    match parse_all "(a b" {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def reports_a_stray_close_paren : Bool :=
    match parse_all ")" {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def parses_several_top_level_forms : Bool :=
    match parse_all "(a) (b) (c)" {
        Result.err _ => false,
        Result.ok forms => I64.beq (List.length forms) 3i64,
    }

// ─── Writer ──────────────────────────────────────────────────────────

#[test]
def writes_a_bare_atom_bare : Bool :=
    String.beq (Sexpr.to_string (sx_atom "Sort")) "Sort"

#[test]
def quotes_an_atom_with_a_space : Bool :=
    String.beq (Sexpr.to_string (sx_atom "a b")) "\"a b\""

#[test]
def writes_an_empty_list : Bool :=
    String.beq (Sexpr.to_string (sx_list List.empty)) "()"

#[test]
def writes_a_list_with_one_element : Bool :=
    String.beq (Sexpr.to_string (sx_list (List.cons (sx_atom "x") List.empty))) "(x)"

#[test]
def writes_a_list_of_three : Bool :=
    let items : List Sexpr :=
        List.cons (sx_atom "a")
            (List.cons (sx_atom "b") (List.cons (sx_atom "c") List.empty)) in
    String.beq (Sexpr.to_string (sx_list items)) "(a b c)"

// ─── Round trip ──────────────────────────────────────────────────────

/// Write, read back, write again: the two renderings must be identical.
///
/// Comparing RENDERINGS rather than structures is deliberate -- `Sexpr` has no
/// derived equality, and a structural comparison would need its own correct
/// implementation, which is the thing under test.
#[test]
def round_trips_a_nested_form : Bool :=
    let source : String := "(decl (axiom Lean.x ((sort ((imax 0 z))))))" in
    match parse_all source {
        Result.err _ => false,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some one => String.beq source (Sexpr.to_string one),
            },
    }

#[test]
def round_trips_an_atom_that_needs_quoting : Bool :=
    let source : String := "\"a(b c\"" in
    match parse_all source {
        Result.err _ => false,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some one => String.beq source (Sexpr.to_string one),
            },
    }

/// A `Name` component can contain a `#`, which `Name.encode` escapes with a
/// backslash. The codec must carry that through untouched, so the test covers a
/// quoted atom holding a backslash.
#[test]
def round_trips_a_backslash : Bool :=
    let source : String := "\"a\\#b\"" in
    match parse_all source {
        Result.err _ => false,
        Result.ok forms =>
            match List.get 0i64 forms {
                Option.none => false,
                Option.some one => String.beq source (Sexpr.to_string one),
            },
    }

/// The error type renders, so a malformed export produces a diagnostic rather
/// than an unprintable value.
/// The error type renders to the string the reader built, so a malformed
/// export produces a diagnostic rather than an unprintable value.
/// `SexprError.to_string` renders the message the reader built, so a malformed
/// export produces a diagnostic rather than an unprintable value.
#[test]
def renders_an_error : Bool :=
    match parse_all ")" {
        Result.err e => String.contains (show_error e) "paren",
        Result.ok _ => false,
    }

/// `SexprError.to_string` through an annotated parameter. The annotation is what
/// pins the `Result.err` payload's type: `parse_all` returns
/// `Result (List Sexpr) SexprError`, and an unannotated binder lets the payload
/// be inferred from its FIRST use, which is the string operation rather than the
/// error type.
def show_error (e : SexprError) : String :=
    SexprError.to_string e
