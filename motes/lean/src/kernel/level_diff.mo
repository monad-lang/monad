/// A level-equivalence differential harness: our `Level.is_equiv` against Lean's
/// `Level.isEquiv`, over a generated corpus.
///
/// ## Why a separate program and not a `#[test]`
///
/// The corpus is 2000 lines produced by `lean --run lean/GenDiff.lean`, which is
/// a Lean program and cannot run inside a Monad test. So this takes the corpus as
/// a file argument and reports disagreements; `monad test` cannot do that, and
/// embedding a generated corpus in source would make the test assert whatever we
/// happened to generate rather than what Lean says.
///
///     lean --run motes/lean/lean/GenDiff.lean > cases.sexpr
///     monad run motes/lean/src/kernel/level_diff.mo cases.sexpr
///
/// Each line is `(level <a> <b> <yes|no> <Lean's normal form or n/a>)`.
///
/// ## What a disagreement means
///
/// `Level.is_equiv` decides whether two references to the same constant agree,
/// so a wrong answer turns definitionally equal terms into a type mismatch with
/// no term-level symptom: the reader sees two terms that look different and
/// cannot tell whether the kernel is right. That was the shape of the Lean
/// arena's `Nat.brecOn` rejection, and a self-consistent normalizer is invisible
/// to self-consistent testing -- which is the whole reason the answers have to
/// come from Lean.
use std::io {IO.println, IO.read_file}
use std::path {Path, Path.of, PathError.to_string}
use std::list {}
use lib::codec::sexpr {parse_all, Sexpr, Sexpr.to_string}
use lib::codec::decl {decode_level}
use lib::kernel::level {Level, Level.is_equiv}

/// The `n`-th element of a parenthesis group.
def sx_nth (sx : Sexpr) (n : I64) : Option Sexpr :=
    match sx {
        sx_atom _ => Option.none,
        sx_quoted _ => Option.none,
        sx_list items => List.get n items,
    }

/// One parsed case: the two levels and Lean's verdict.
type LvCase { lvcase (a : Level) (b : Level) (lean_says : Bool) }

/// Parse one line into a case, or `none` when it is not a `level` line (the
/// corpus also carries term cases from the same generator).
def parse_case (text : String) : Option LvCase :=
    match parse_all text {
        Result.err _ => Option.none,
        Result.ok forms =>
            match forms {
                List.empty => Option.none,
                List.cons sx _ => case_of_sx sx,
            },
    }

def case_of_sx (sx : Sexpr) : Option LvCase :=
    match sx_nth sx 0i64 {
        Option.none => Option.none,
        Option.some head =>
            match head {
                sx_atom tag =>
                    match String.beq tag "level" {
                        false => Option.none,
                        true =>
                            match sx_nth sx 1i64 {
                                Option.none => Option.none,
                                Option.some a_sx =>
                                    match sx_nth sx 2i64 {
                                        Option.none => Option.none,
                                        Option.some b_sx =>
                                            match sx_nth sx 3i64 {
                                                Option.none => Option.none,
                                                Option.some v_sx =>
                                                    match decode_level a_sx {
                                                        Option.none => Option.none,
                                                        Option.some a =>
                                                            match decode_level b_sx {
                                                                Option.none => Option.none,
                                                                Option.some b => case_verdict a b v_sx,
                                                            },
                                                    },
                                            },
                                    },
                            },
                    },
                _ => Option.none,
            },
    }

/// Lean's verdict atom: `yes` or `no`.
def case_verdict (a : Level) (b : Level) (v : Sexpr) : Option LvCase :=
    match v {
        sx_atom t =>
            match String.beq t "yes" {
                true => Option.some (lvcase a b true),
                false => Option.some (lvcase a b false),
            },
        _ => Option.none,
    }

/// Whether two `Bool`s agree.
def bool_same (a b : Bool) : Bool :=
    match a {
        true => b,
        false => Bool.not b,
    }

/// One line's verdict: which of Lean and we disagreed, if either.
def check_of (c : LvCase) : String :=
    match c {
        lvcase a b lean_says =>
            match bool_same (Level.is_equiv a b) lean_says {
                true => "",
                false =>
                    String.concat "DISAGREE: lean says "
                        (String.concat (if lean_says then "yes" else "no")
                            (String.concat ", we say "
                                (String.concat (if Level.is_equiv a b then "yes" else "no")
                                    (String.concat " | a = " (String.concat (Level.to_string a)
                                        (String.concat " | b = " (Level.to_string b))))))),
            },
    }

/// Every disagreement, as one blob of text (empty when we agree everywhere).
#[terminating]
def disagreements (lines : List String) (acc : String) : String :=
    match lines {
        List.empty => acc,
        List.cons line rest =>
            match parse_case line {
                Option.none => disagreements rest acc,
                Option.some c =>
                    match String.beq (check_of c) "" {
                        true => disagreements rest acc,
                        false => disagreements rest (String.concat acc (String.concat (check_of c) "\n")),
                    },
            },
    }

/// How many lines were level cases.
#[terminating]
def count_cases (lines : List String) (n : I64) : I64 :=
    match lines {
        List.empty => n,
        List.cons line rest =>
            match parse_case line {
                Option.none => count_cases rest n,
                Option.some _ => count_cases rest (I64.add n 1i64),
            },
    }

/// Walk every line, printing disagreements and a summary.
def run_corpus (lines : List String) : IO Unit := do {
    IO.println (disagreements lines "");
    IO.println (String.concat "checked " (I64.to_string (count_cases lines 0i64)));
}

/// Read the corpus from `p` and run it.
def read_and_run (p : Path) : IO I64 := do {
    let text_or <- IO.read_file p;
    match text_or {
        Result.err _ => do {
            IO.println "cannot read the corpus";
            return 2i64
        },
        Result.ok text => do {
            run_corpus (String.split text "\n");
            return 0i64
        },
    }
}

/// Read the corpus and report.
def main (argv : List String) : IO I64 := do {
    match argv {
        List.empty => do {
            IO.println "usage: level_diff <cases.sexpr>";
            return 2i64
        },
        List.cons path _ => do {
            match Path.of path {
                Result.err e => do {
                    IO.println
                        (String.concat "cannot read the corpus: "
                            (PathError.to_string e));
                    return 2i64
                },
                Result.ok p => read_and_run p,
            }
        },
    }
}
