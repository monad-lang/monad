/// `canebrake` -- run a JavaScript file.
///
/// Phase 0's binary: it reads the file, compiles it through the (currently
/// identity-shaped) pipeline, runs it, and exits with the class's code. The
/// argument surface is the one the plan fixes (§Phase 6):
///
///     canebrake run FILE [--fuel N]
///     canebrake lex FILE
///     canebrake parse FILE
///     canebrake test262 DIR [--limit N] [--fuel N] [--harness DIR]
///
/// Exit codes are `CbError.exit_code`'s: `0` success, `1` usage/trap, `2` lex,
/// `3` parse, `4` link, `5` throw, `6` out of fuel, `7` unsupported feature.
use std::io {IO.println, IO.read_file, IO.write_stderr}
use std::path {Path, PathError, Path.of, Path.parent, Path.child}
use lib::error {CbError, CbErrorKind, CbSpan, cb_error, CbError.render_message, CbError.exit_code}
use lib::pipeline {CbProgram, cb_host_stdout, cb_compile, cb_run_reporting, cb_run_reporting_interp}
use lib::lexer {cb_lex}
use lib::token {CbTok}
use lib::parse {cb_tok_text}
use lib::error {CbError.render_message}
use lib::parse {cb_parse_tokens, cb_tok_text}
use lib::ast {CbScript.render}
use lib::test262 {cb_test262_run}

def usage : String :=
    String.concat "usage: canebrake run FILE [--fuel N] [--interp]\n       canebrake lex FILE\n"
        (String.concat "       canebrake parse FILE\n"
            "       canebrake test262 DIR [--limit N] [--fuel N] [--harness DIR]")

def main (args : List String) : IO I64 :=
    match args {
        List.empty => refuse usage,
        List.cons verb rest => dispatch verb rest,
    }

/// A usage error: the message, then exit 1. `1` rather than `2` because `2`
/// is a LEX error, and a shell script that distinguishes them must not see a
/// typo as a bad program.
///
/// To STDERR, like every diagnostic: `canebrake run f.js > out.txt` must capture the
/// program's output alone, which is what §8's differential harness relies on.
def refuse (message : String) : IO I64 := do {
    let _w <- IO.write_stderr (String.concat message "\n");
    return 1i64
}

/// A DIAGNOSTIC: the message, then the exit code its class owns.
///
/// This is the def that makes the header's contract true. A compile or lex failure is
/// not a usage error, and a caller that only reads the code (`error.mo`'s whole point)
/// must be able to tell a parse error (3) from an unsupported construct (7) -- which is
/// the distinction `cb_err_unsupported` exists for.
///
/// The path is a parameter rather than a `String.concat` at the call site so the message
/// and the code are decided together: `run` names a file, but the code must still be the
/// CLASS's, not `refuse`'s blanket 1. The line goes to STDERR for the same reason
/// `refuse`'s does, and here it is load-bearing: a REFUSED program prints nothing on
/// stdout, which is exactly what `node` does for a program it cannot parse.
def diagnosed (path : String) (e : CbError) : IO I64 := do {
    let _w <- IO.write_stderr (String.concat (prefixed path (CbError.render_message e)) "\n");
    return (CbError.exit_code e)
}

def dispatch (verb : String) (rest : List String) : IO I64 :=
    if String.beq verb "run" then run_file rest
    else if String.beq verb "lex" then show_file rest lex_source
    else if String.beq verb "parse" then show_file rest parse_source
    else if String.beq verb "test262" then test262_cmd rest
    else if String.beq verb "help" then refuse usage
    else if String.beq verb "--help" then refuse usage
    else refuse (String.concat "unknown command: " (String.concat verb (String.concat "\n" usage)))

/// `lex FILE` / `parse FILE`: a FILE, then a pure `String -> String` renderer.
///
/// The renderer is a parameter rather than two near-identical defs, and it is PURE, so
/// it can be handed to a helper that only reads the file -- the effect stays at one
/// place, which is what keeps the two verbs from drifting.
def show_file (args : List String) (render : String -> CbShown) : IO I64 :=
    match args {
        List.empty => refuse usage,
        List.cons path rest => do {
            match Path.of path {
                Result.err _ => refuse (String.concat "empty path\n" usage),
                Result.ok valid => read_and_show valid path render,
            }
        },
    }

def read_and_show (valid : Path) (path : String) (render : String -> CbShown) : IO I64 := do {
    let read <- IO.read_file valid;
    match read {
        Result.err e => refuse (String.concat "cannot read " (String.concat path
            (String.concat ": " e.message))),
        Result.ok source => show_rendered source path render,
    }
}

def show_rendered (source : String) (path : String) (render : String -> CbShown) : IO I64 := do {
    let shown := render source;
    let _w <- IO.println shown.text;
    return shown.code
}

/// A rendered result and whether it SUCCEEDED, plus the failure's exit code when it
/// did not, so a `lex` or `parse` failure reports its own class rather than one
/// catch-all code. A `lex` or `parse` failure that exited 0 would be indistinguishable
/// from a pass to any script that checks the code.
pub struct CbShown {
    text : String,
    ok : Bool,
    code : I64,
}

/// The token list, one per line, then the EOF sentinel's kind. A lex failure is
/// rendered with its position and reported at ITS class's exit code.
def lex_source (source : String) : CbShown :=
    match cb_lex source {
        Result.err e => cb_shown_err e,
        Result.ok toks => cb_shown_ok (cb_render_tokens toks List.empty),
    }

def cb_shown_ok (text : String) : CbShown :=
    let s : CbShown := { text := text, ok := true, code := 0i64 } in s

/// A failure, carrying the class's exit code rather than a constant.
def cb_shown_err (e : CbError) : CbShown :=
    let s : CbShown := { text := CbError.render_message e, ok := false, code := CbError.exit_code e } in s

/// The token list with its separators, in source order.
#[terminating]
def cb_render_tokens (toks : List CbTok) (acc : List String) : String :=
    match toks {
        List.empty => String.concat_list (List.reverse acc),
        List.cons t rest => cb_render_tokens rest (List.cons (String.concat (cb_tok_text t) " ") acc),
    }

/// The parse tree, one statement per line. A parse failure is rendered with its
/// position, and reports the code its class owns (3 for a parse error, 7 for a
/// construct a later phase owns).
def parse_source (source : String) : CbShown :=
    match cb_lex source {
        Result.err e => cb_shown_err e,
        Result.ok toks =>
            match cb_parse_tokens toks {
                Result.err e => cb_shown_err e,
                Result.ok script => cb_shown_ok (CbScript.render script),
            },
    }

/// `run FILE [--fuel N]`.
def run_file (args : List String) : IO I64 :=
    match args {
        List.empty => refuse usage,
        List.cons path rest => do {
            let fuel : I64 := cb_fuel_arg rest;
            let interp : Bool := cb_has_flag rest "--interp";
            // A path from ARGV is validated rather than wrapped: `Path.of`
            // rejects the empty string, and a caller that typed nothing
            // should hear that here rather than from `open("")`.
            match Path.of path {
                Result.err _ => refuse (String.concat "empty path\n" usage),
                Result.ok valid => load_and_run valid path fuel interp,
            }
        },
    }

/// Whether `flag` appears in the arguments. The fuel parser skips unknown
/// flags the same way, so `--interp` never disturbs `--fuel`.
def cb_has_flag (args : List String) (flag : String) : Bool :=
    cb_has_flag_go args flag

#[terminating]
def cb_has_flag_go (args : List String) (flag : String) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            if String.beq a flag then true else cb_has_flag_go rest flag,
    }

/// Run the compiled program, or report why it did not compile.
///
/// The two stages are separate defs rather than one `do` block with a
/// `match`, because a `return` nested inside a match arm in a `do` block is
/// a shape this checker mishandles (AGENTS.md's "nested `return` is not
/// supported": it surfaced here as an empty-message trap at run time).
/// Read `valid`, then compile and run it. A separate def so the read error
/// and the compile error are each reported at their own site.
def load_and_run (valid : Path) (path : String) (fuel : I64) (interp : Bool) : IO I64 := do {
    let read <- IO.read_file valid;
    match read {
        Result.err e => refuse (String.concat "cannot read " (String.concat path
            (String.concat ": " e.message))),
        Result.ok source => execute source path fuel interp,
    }
}

def execute (source : String) (path : String) (fuel : I64) (interp : Bool) : IO I64 := do {
    let compiled <- cb_compile source;
    match compiled {
        Result.err e => diagnosed path e,
        Result.ok program =>
            if interp then run_program_interp program fuel
            else run_program program fuel,
    }
}

def run_program (program : CbProgram) (fuel : I64) : IO I64 :=
    cb_run_reporting program (cb_host_stdout fuel)

/// The interpreter path only, for `--interp`: the benchmark and differential
/// legs time the two engines on the same script.
def run_program_interp (program : CbProgram) (fuel : I64) : IO I64 :=
    cb_run_reporting_interp program (cb_host_stdout fuel)

def prefixed (path : String) (message : String) : String :=
    String.concat path (String.concat ": " message)

/// `--fuel N`, defaulting to the deny host's finite budget. A missing or
/// unparseable value keeps the default rather than failing: the budget is a
/// host PROTECTION, and refusing to run because it was misspelled would be
/// the protection working against the user.
def cb_fuel_arg (args : List String) : I64 :=
    cb_fuel_go args

#[partial]
def cb_fuel_go (args : List String) : I64 :=
    match args {
        List.empty => 10000000i64,
        List.cons a rest =>
            if String.beq a "--fuel" then cb_fuel_value rest
            else cb_fuel_go rest,
    }

def cb_fuel_value (args : List String) : I64 :=
    match args {
        List.cons v _ => cb_parse_i64 v,
        List.empty => 10000000i64,
    }

/// A decimal `I64`, or the default. Deliberately local: `cli` has one
/// (`Cli.parse_i64`), but a JavaScript engine must not depend on the
/// argument parser of the compiler that embeds it -- that is the whole point
/// of §2 keeping this mote out of the compiler's closure.
def cb_parse_i64 (s : String) : I64 :=
    cb_parse_i64_go (String.to_list s) 0i64

/// Consumes `bytes` element by element, so no binder is named twice.
#[terminating]
def cb_parse_i64_go (bytes : List U8) (acc : I64) : I64 :=
    match bytes {
        List.empty => acc,
        List.cons b rest => cb_parse_digit b rest acc,
    }

/// `digits` rather than `b`: a pattern binder is affine, and both the reject
/// arm and the arithmetic would otherwise mention it.
#[terminating]
def cb_parse_digit (b : U8) (rest : List U8) (acc : I64) : I64 :=
    let d : I64 := U8.to_i64 b in
    if Bool.or (I64.lt d 48i64) (I64.gt d 57i64) then 10000000i64
    else cb_parse_i64_go rest (acc * 10i64 + (d - 48i64))

// ─── the test262 harness verb ───

/// `test262 DIR [--limit N] [--fuel N] [--harness DIR]`: run the Test262
/// harness (lib::test262) over DIR -- the test262 `test/` directory -- and
/// print one RESULT line per top-level directory plus a TOTAL. The exit code
/// is 0 unless the arguments are wrong: conformance failures are DATA in the
/// report, not a process failure, because the gate asserts floors on the
/// pass counts rather than demanding zero failures.
def test262_cmd (args : List String) : IO I64 :=
    match args {
        List.empty => refuse usage,
        List.cons dir rest => test262_dir dir rest,
    }

def test262_dir (dir : String) (rest : List String) : IO I64 := do {
    match Path.of dir {
        Result.err _ => refuse (String.concat "empty path\n" usage),
        Result.ok root => run_test262 root rest,
    }
}

/// The argument list is affine and three option scans would each need it,
/// so it is cloned into three owners up front -- the same idiom parse.mo
/// uses for a list read twice.
def run_test262 (root : Path) (args : List String) : IO I64 :=
    match Clone.clone args {
        Pair.pair a_limit a_rest => run_test262_split root a_limit a_rest,
    }

def run_test262_split (root : Path) (a_limit : List String) (a_rest : List String) : IO I64 :=
    match Clone.clone a_rest {
        Pair.pair a_fuel a_harness => run_test262_owned root a_limit a_fuel a_harness,
    }

def run_test262_owned (root : Path) (a_limit : List String) (a_fuel : List String)
    (a_harness : List String) : IO I64 :=
    match cb_harness_arg a_harness root {
        Result.err _ => refuse (String.concat "invalid --harness path\n" usage),
        Result.ok harness => run_test262_go root a_limit a_fuel harness,
    }

def run_test262_go (root : Path) (a_limit : List String) (a_fuel : List String)
    (harness : Path) : IO I64 := do {
    let limit := cb_limit_arg a_limit;
    let fuel := cb_fuel_arg a_fuel;
    let rc <- cb_test262_run root harness limit fuel;
    return rc
}

/// `--limit N`, defaulting to 0 (no cap). The cap applies per top-level
/// directory, which is what makes a bounded gate leg representative.
def cb_limit_arg (args : List String) : I64 :=
    match cb_flag_value args "--limit" {
        Option.some v => cb_parse_i64 v,
        Option.none => 0i64,
    }

/// `--harness DIR`, defaulting to the test262 layout: the `harness/`
/// sibling of the `test/` directory the cases were read from. A DIR from
/// ARGV is validated with `Path.of` rather than wrapped unchecked, the same
/// rule an ARGV path follows everywhere else in this file.
def cb_harness_arg (args : List String) (root : Path) : Result PathError Path :=
    match cb_flag_value args "--harness" {
        Option.some d => Path.of d,
        Option.none => Result.ok (cb_default_harness root),
    }

def cb_default_harness (root : Path) : Path :=
    match Path.parent root {
        Option.some p => Path.child p "harness",
        Option.none => root,
    }

/// The value after a `--flag`, or none when the flag is absent or last.
#[terminating]
def cb_flag_value (args : List String) (flag : String) : Option String :=
    match args {
        List.empty => Option.none,
        List.cons a rest => cb_flag_value_step a rest flag,
    }

#[terminating]
def cb_flag_value_step (a : String) (rest : List String) (flag : String) : Option String :=
    if String.beq a flag then cb_flag_value_head rest
    else cb_flag_value rest flag

def cb_flag_value_head (rest : List String) : Option String :=
    match rest {
        List.empty => Option.none,
        List.cons v _ => Option.some v,
    }
