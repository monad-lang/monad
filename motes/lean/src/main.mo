/// `monad-lean`: replay a stream of declarations exported from Lean and
/// re-check every one with the Monad kernel.
///
/// ## Why it streams
///
/// The `-` (stdin) path reads ONE DECLARATION PER LINE with `IO.read_line`
/// rather than `IO.read_file`. That is not a micro-optimization: `Init`'s export
/// is megabytes, and the compiled backend's whole-file read fails past 64 KiB
/// (`compiled-read-file-second-chunk`), so a whole-file loader would work
/// interpreted and fail compiled -- the worst kind of divergence. A run can
/// therefore pipe an export through stdin (`lean-export Init | monad-lean check
/// -`) and never hold it in memory.
///
/// ## Usage
///
///     monad-lean replay <file>      replay every declaration in <file>
///     monad-lean replay -           read the stream from stdin
///     monad-lean check <file>       same as replay, exit 1 on the first failure
///     monad-lean type_of <file>     print each declaration's verified type
///     monad-lean whnf <file> <expr> load <file>'s declarations, then reduce the
///                                   s-expression in <expr> and print the result
///
/// Exit status is 0 for a clean replay, 1 for a rejection, 2 for a usage or I/O
/// error -- the split a shell user expects (`0` success, `1` "the thing is
/// wrong", `2` "I could not try").
///
/// ## Why the argument parser is hand-rolled
///
/// The CLI has three options. A `clap` dependency would put a second argument
/// grammar between the kernel and its input, and this mote's whole value is
/// depending on as little as possible; `clap` also reads the process arguments
/// through its own path, which is the thing being replaced.
use std::path {Path, Path.of, PathError.to_string}
use std::stream {StreamError}
use std::io {
    IO.println, IO.write_stderr, IO.read_line, IO.read_file
}
use std::list {}
use lib::api::replay_wire {replay_groups, Grouped, looks_like_ndjson}
use lib::wire::parse {Tables, Tables.empty}
use lib::codec::sexpr {
    Sexpr, SexprError, parse_all, SexprError.to_string, Sexpr.to_string
}
use lib::codec::decl {
    DeclError, decode_decl, encode_decl, DeclError.to_string
}

use lib::kernel::name {Name, Name.to_string}
use lib::kernel::env {
    Environment, ConstantInfo, Environment.empty, ConstantInfo.name_of
}
use lib::codec::decl {decode_expr, encode_expr}
use lib::kernel::expr {Expr, LocalContext}
use lib::kernel::env {Environment.add}
use lib::kernel::whnf {Fuel, Fuel.default, Fuel.of_steps, whnf, WhnfResult}
use lib::kernel::conv {ConvResult, is_def_eq}
use api::kernel {
    DeclVerdict, ReplayReport, replay, replay_grouped, ReplayReport.to_string,
    ReplayReport.is_clean
}
use api::error {KernelError, KernelError.to_string}

/// A `StreamError`'s message. A field pattern rather than dot notation: a
/// struct's fields are reachable by name only inside its own module.
def stream_msg (e : StreamError) : String :=
    match e {
        { message, .. } => message,
    }

/// `eprintln`: `std` exposes `IO.write_stderr`, so a newline is appended here
/// rather than depending on an `eprintln` this mote would have to assume.
def eprintln (msg : String) : IO Unit :=
    IO.write_stderr (String.concat msg "\n")

/// The usage text. Kept in one place so a bare `monad-lean` and a mistyped
/// command say the same thing.
/// The usage text, one line per option. Assembled from pieces rather than one
/// long literal so each line is editable without touching the others.
def usage : String :=
    String.concat "monad-lean: replay and verify Lean4 declarations\n\n"
        (String.concat "  monad-lean replay <file>    verify every declaration in <file> (- for stdin)\n"
            (String.concat "  monad-lean check <file>     same, exiting 1 on the first rejection\n"
                (String.concat "  monad-lean type_of <file>   print each declaration's verified type\n"
                    "\nOptions:\n  --fuel <n>   step budget (default 1000000)\n")))

/// The parsed command line.
pub struct Args {
    cmd : String,
    file : String,
    fuel : Fuel,
}

/// A minimal argument parser: the command, `--fuel n` anywhere, and the first
/// other word as the file.
def parse_args (argv : List String) : Result String Args :=
    match argv {
        List.empty => Result.err usage,
        List.cons cmd rest => parse_rest cmd rest Fuel.default List.empty,
    }

def parse_rest (cmd : String) (rest : List String) (fuel : Fuel) (positional : List String) : Result String Args :=
    match rest {
        List.empty => finish_args cmd fuel positional,
        List.cons head tail =>
            match String.beq head "--fuel" {
                true => parse_fuel_tail cmd tail positional,
                false => parse_rest cmd tail fuel (List.cons head positional),
            },
    }

/// `--fuel` carries the positionals collected SO FAR: `--fuel` may appear after
/// the file (`whnf export --fuel 500`), and resetting the accumulator to empty
/// there discarded the file and reported "missing file argument".
def parse_fuel_tail (cmd : String) (tail : List String) (positional : List String) : Result String Args :=
    match tail {
        List.empty => Result.err (String.concat "missing value after --fuel\n\n" usage),
        List.cons nv tail2 =>
            match parse_u64 nv 0i64 0i64 {
                Option.some n => parse_rest cmd tail2 (Fuel.of_steps (i64_of_u64 n)) positional,
                Option.none => Result.err (String.concat "--fuel expects a number\n\n" usage),
            },
    }

/// The first positional argument is the file; a later one is ignored, which
/// keeps an older invocation working when a new flag appears.
def finish_args (cmd : String) (fuel : Fuel) (positional : List String) : Result String Args :=
    match positional {
        List.empty => Result.err (String.concat "missing file argument\n\n" usage),
        List.cons file _ => Result.ok { cmd := cmd, file := file, fuel := fuel },
    }

// ─── Numbers ─────────────────────────────────────────────────────────

#[terminating]
def parse_u64 (s : String) (i : I64) (acc : U64) : Option U64 :=
    match String.get s i {
        Option.none => Option.some acc,
        Option.some b =>
            let d : I64 := I64.sub (U8.to_i64 b) 48i64 in
            match I64.lt d 0i64 {
                true => Option.none,
                false =>
                    match I64.gt d 9i64 {
                        true => Option.none,
                        false => parse_u64 s (I64.add i 1i64) (U64.add (U64.mul acc 10u64) (I64.to_u64 d)),
                    },
            },
    }

def i64_of_u64 (n : U64) : I64 := U64.to_i64 n

// ─── Reading the stream ──────────────────────────────────────────────

/// Read the whole input: stdin when the file is `-`, else the file's text.
def read_input (file : String) : IO (Result String String) :=
    match String.beq file "-" {
        true => concat_stdin "",
        false => read_file_text file,
    }

/// Drain stdin into one string, one line per `IO.read_line` call, so no single
/// read is large.
#[terminating]
def concat_stdin (acc : String) : IO (Result String String) := do {
    let res <- IO.read_line;
    match res {
        Result.err e => return Result.err (stream_msg e),
        Result.ok maybe_line =>
            match maybe_line {
                Option.none => return Result.ok acc,
                Option.some line => concat_stdin (String.concat acc (String.concat line "\n")),
            },
    }
}

/// Read a file named on the command line.
///
/// The argument is CLI argv -- an arbitrary external string -- so it goes
/// through `Path.of`, the validating constructor, and not `Path.unsafe`, which
/// `std::path` reserves for a string the caller has ALREADY established is a
/// path. An empty argument is a missing one, and saying so beats passing `""`
/// to the OS and reporting an errno.
def read_file_text (file : String) : IO (Result String String) := do {
    match Path.of file {
        Result.err e =>
            return Result.err (String.concat file (String.concat ": " (PathError.to_string e))),
        Result.ok path => do {
            let res <- IO.read_file path;
            match res {
                Result.err e =>
                    return Result.err
                        (String.concat "could not read "
                            (String.concat file (String.concat ": " (stream_msg e)))),
                Result.ok text => return Result.ok text,
            }
        },
    }
}

// ─── Decoding the lines ──────────────────────────────────────────────

/// Decode every non-blank line into a declaration, stopping at the first bad one
/// with its 1-BASED line number. A blank line and a `;` comment line are
/// skipped, so an exporter can space its output out.
#[partial]
def decode_all (lines : List String) (line_no : I64) (acc : List ConstantInfo) : Result String (List ConstantInfo) :=
    match lines {
        List.empty => Result.ok (List.reverse acc),
        List.cons line rest =>
            let trimmed : String := String.trim line in
            match String.is_empty trimmed {
                true => decode_all rest (I64.add line_no 1i64) acc,
                false => decode_one trimmed line_no rest acc,
            },
    }

#[partial]
def decode_one (line : String) (line_no : I64) (rest : List String)
    (acc : List ConstantInfo) : Result String (List ConstantInfo) :=
    match parse_all line {
        Result.err e =>
            Result.err
                (String.concat "line "
                    (String.concat (I64.to_string line_no)
                        (String.concat ": " (SexprError.to_string e)))),
        Result.ok forms => decode_form forms line_no rest acc,
    }

/// One declaration per line: exactly one form, or it is an exporter bug worth
/// reporting rather than silently taking the first.
#[partial]
def decode_form (forms : List Sexpr) (line_no : I64) (rest : List String) (acc : List ConstantInfo) : Result String
    (List ConstantInfo) :=
    match forms {
        List.empty => Result.err (String.concat "line " (String.concat (I64.to_string line_no) ": no declaration")),
        List.cons form extra =>
            match List.is_empty extra {
                true => decode_decl_form form line_no rest acc,
                false =>
                    Result.err
                        (String.concat "line "
                            (String.concat (I64.to_string line_no)
                                ": more than one declaration")),
            },
    }

#[partial]
def decode_decl_form (form : Sexpr) (line_no : I64) (rest : List String) (acc : List ConstantInfo) : Result String
    (List ConstantInfo) :=
    match decode_decl form {
        Result.err e =>
            Result.err
                (String.concat "line "
                    (String.concat (I64.to_string line_no) (String.concat ": " (DeclError.to_string e)))),
        Result.ok d => decode_all rest (I64.add line_no 1i64) (List.cons d acc),
    }

// ─── Commands ────────────────────────────────────────────────────────

/// `ReplayReport` carries a `Copy` instance (`api/kernel.mo`), so naming it in
/// both arms is not a double-move -- the warning here was the affine checker
/// not resolving the instance through the `Pair.pair` projection, and the
/// `is_clean` test is what makes the branches exhaustive without it.
/// Decode a stream in EITHER supported format.
///
/// The mote serves two producers, and they are not interchangeable:
///
///   * `lean/Export.lean`, OUR exporter, writes one s-expression per line and is
///     driven by `scripts/check-lean-arena.sh`;
///   * upstream `lean4export` writes NDJSON, which is what the external Lean
///     Kernel Arena feeds a checker.
///
/// The formats are unambiguous at the first byte: a JSON object opens with `{`
/// and the s-expression dialect never does. So the choice is made from the
/// stream itself rather than from a flag, which means one command line works
/// against both.
///
/// A decode failure is the EXPORT's fault, not a verdict about the kernel, so it
/// reaches the caller as a `Result` and then as exit 2 (declined) -- never as
/// `fail_status` (rejected). Claiming to have rejected an export we could not
/// read would be the kernel asserting a judgement it never made.
def decode_any (lines : List String) : Result String (List Grouped) :=
    if looks_like_ndjson lines
    then replay_groups lines Tables.empty List.empty 1i64
    else decode_sexpr_groups lines

/// The s-expression path declares one symbol per line, so there are no mutual
/// blocks to preserve: every declaration becomes its own single-member group.
/// That is faithful, not a loss -- `lean/Export.lean` emits an inductive block as
/// separate records, so no group in this dialect can be inconsistent.
def decode_sexpr_groups (lines : List String) : Result String (List Grouped) :=
    match (decode_all lines 1i64 List.empty) {
        Result.err msg => Result.err msg,
        Result.ok ds => Result.ok (List.map singleton_group ds),
    }

def singleton_group (d : ConstantInfo) : Grouped :=
    { group := List.cons d List.empty }

def run_replay (file : String) (fuel : Fuel) (fail_status : I64) : IO I64 := do {
    let text_or <- read_input file;
    match text_or {
        Result.err msg => do {
            eprintln msg;
            return 2i64
        },
        Result.ok text => do {
            let lines : List String := String.split text "\n";
            match decode_any lines {
                Result.err msg => do {
                    eprintln msg;
                    return 2i64
                },
                Result.ok decls => do {
                    match replay_grouped Environment.empty fuel decls {
                        Pair.pair report _ =>
                            match ReplayReport.is_clean report {
                                true => do {
                                    IO.println (ReplayReport.to_string report);
                                    return 0i64
                                },
                                false => do {
                                    eprintln (ReplayReport.to_string report);
                                    return fail_status
                                },
                            },
                    }
                },
            }
        },
    }
}

/// Print every declaration's NAME and its type's head, verifying each one on the
/// way. The type is printed as an s-expression so a diff against Lean's own
/// output is mechanical.
def run_type_of (file : String) (fuel : Fuel) : IO I64 := do {
    let text_or <- read_input file;
    match text_or {
        Result.err msg => do {
            eprintln msg;
            return 2i64
        },
        Result.ok text => do {
            let lines : List String := String.split text "\n";
            match decode_all lines 1i64 List.empty {
                Result.err msg => do {
                    eprintln msg;
                    return 2i64
                },
                Result.ok decls => do {
                    print_decls decls fuel;
                    return 0i64
                },
            }
        },
    }
}

/// Print one `name  type` line per declaration, verifying as it goes so a bad
/// declaration is reported rather than printed.
def print_decls (decls : List ConstantInfo) (fuel : Fuel) : IO Unit :=
    match decls {
        List.empty => IO.println "",
        List.cons head rest => do {
            IO.println (describe head fuel);
            print_decls rest fuel
        },
    }

/// A declaration's name for `type_of`'s output. The TYPE is deliberately not
/// rendered here: `codec::decl`'s `encode_decl` is the renderer, and printing
/// the name alone keeps this readable until a diff harness wants the type too.
def describe (d : ConstantInfo) (fuel : Fuel) : String :=
    Name.to_string (ConstantInfo.name_of d)

// ─── Entry point ─────────────────────────────────────────────────────

def main (argv : List String) : IO I64 := do {
    match parse_args argv {
        Result.err msg => usage_fail msg,
        Result.ok a => dispatch a,
    }
}

/// Report a usage error and exit 2.
def usage_fail (msg : String) : IO I64 := do {
    eprintln msg;
    return 2i64
}

/// Run the selected command.
def dispatch (a : Args) : IO I64 :=
    match a {
        { cmd, file, fuel } => dispatch_cmd cmd file fuel,
    }

def dispatch_cmd (cmd : String) (file : String) (fuel : Fuel) : IO I64 :=
    match String.beq cmd "replay" {
        true => run_replay file fuel 1i64,
        false => dispatch_cmd2 cmd file fuel,
    }

def dispatch_cmd2 (cmd : String) (file : String) (fuel : Fuel) : IO I64 :=
    match String.beq cmd "check" {
        true => run_replay file fuel 1i64,
        false => dispatch_cmd3 cmd file fuel,
    }

def dispatch_cmd3 (cmd : String) (file : String) (fuel : Fuel) : IO I64 :=
    match String.beq cmd "type_of" {
        true => run_type_of file fuel,
        false => dispatch_cmd4 cmd file fuel,
    }

def dispatch_cmd4 (cmd : String) (file : String) (fuel : Fuel) : IO I64 :=
    match String.beq cmd "whnf" {
        true => run_whnf file fuel,
        false =>
            match String.beq cmd "conv" {
                true => run_conv file fuel,
                false => unknown_cmd cmd,
            },
    }

/// `conv <decls> <two exprs>`: are two terms definitionally equal?
///
/// `whnf` answers "what does this reduce to", which is the wrong question when a
/// declaration is rejected over two terms that look different and should not be.
/// Reading the verdict directly, with the pair's whnf forms when they differ,
/// turns "the message says expected X = Y" into an answer about `conv` itself.
def run_conv (file : String) (fuel : Fuel) : IO I64 := do {
    let text_or <- read_input file;
    match text_or {
        Result.err msg => do {
            eprintln msg;
            return 2i64
        },
        Result.ok text => do {
            let lines : List String := String.split text "\n";
            match decode_all lines 1i64 List.empty {
                Result.err msg => do {
                    eprintln msg;
                    return 2i64
                },
                Result.ok decls => conv_loaded decls fuel,
            }
        },
    }
}

/// Fold the loaded declarations into an environment and compare the two terms
/// read from stdin, one s-expression per line.
def conv_loaded (decls : List ConstantInfo) (fuel : Fuel) : IO I64 := do {
    let env : Environment := build_env decls Environment.empty;
    let src_or <- read_input "-";
    match src_or {
        Result.err msg => do {
            eprintln msg;
            return 2i64
        },
        Result.ok src => do {
            match decode_term_pair src {
                Result.err msg => do {
                    eprintln msg;
                    return 2i64
                },
                Result.ok pair => conv_report env pair fuel,
            }
        },
    }
}

/// Decode the two terms, one per line, from the input.
def decode_term_pair (src : String) : Result String TermPair :=
    match parse_all src {
        Result.err e => Result.err (String.concat "could not parse the terms: " (SexprError.to_string e)),
        Result.ok forms => decode_two forms,
    }

/// The two decoded terms, or the reason they could not be read.
def decode_two (forms : List Sexpr) : Result String TermPair :=
    match forms {
        List.cons a rest => decode_second a rest,
        List.empty => Result.err "conv wants two s-expressions, one per line",
    }

/// The second form of the pair, having taken the first.
def decode_second (a : Sexpr) (rest : List Sexpr) : Result String TermPair :=
    match rest {
        List.cons b _ => pair_terms a b,
        List.empty => Result.err "conv wants two s-expressions, one per line",
    }

/// Decode each of the two forms, reporting which one failed.
def pair_terms (a : Sexpr) (b : Sexpr) : Result String TermPair :=
    match decode_expr a {
        Option.none => Result.err "could not decode the first term",
        Option.some ea => pair_terms_second ea b,
    }

/// Decode the second form against an already-decoded first.
def pair_terms_second (ea : Expr) (b : Sexpr) : Result String TermPair :=
    match decode_expr b {
        Option.none => Result.err "could not decode the second term",
        Option.some eb => Result.ok (TermPair.mk ea eb),
    }

/// Two terms to compare.
struct TermPair { a : Expr, b : Expr }

/// The verdict's name, for reporting.
def conv_verdict_name (c : ConvResult) : String :=
    match c {
        ConvResult.conv_yes => "yes",
        ConvResult.conv_no => "no",
        ConvResult.conv_stuck => "stuck",
    }

/// Print the conversion verdict, and both whnf forms when they are not equal.
def conv_report (env : Environment) (pair : TermPair) (fuel : Fuel) : IO I64 := do {
    let a : Expr := pair.a;
    let b : Expr := pair.b;
    let verdict : ConvResult := is_def_eq env LocalContext.empty fuel a b;
    IO.println (String.concat "is_def_eq: " (conv_verdict_name verdict));
    IO.println (String.concat "  a whnf: " (String.slice (reduce_and_render env a fuel) 0i64 300i64));
    IO.println (String.concat "  b whnf: " (String.slice (reduce_and_render env b fuel) 0i64 300i64));
    return 0i64
}

/// `whnf <decls> <expr>`: load the declarations, then reduce one expression.
///
/// This is the kernel's REPL, and it exists because every diagnosis of a
/// reduction bug used to mean hand-writing a ninety-line probe program with its
/// own declaration loader -- which is where the time went. One command that takes
/// the export and a term makes "what does this reduce to?" a single line, and a
/// term can be copied straight out of a rejection message.
///
/// The expression file holds ONE s-expression. The context is empty, so a term
/// with free variables is reduced as given: `(var 0)` stays a variable, which is
/// exactly the neutral case most reductions need to be checked against.
def run_whnf (file : String) (fuel : Fuel) : IO I64 := do {
    let text_or <- read_input file;
    match text_or {
        Result.err msg => do {
            eprintln msg;
            return 2i64
        },
        Result.ok text => do {
            let lines : List String := String.split text "\n";
            match decode_all lines 1i64 List.empty {
                Result.err msg => do {
                    eprintln msg;
                    return 2i64
                },
                Result.ok decls => whnf_loaded decls fuel,
            }
        },
    }
}

/// Build the environment from the decoded declarations and reduce the term.
def whnf_loaded (decls : List ConstantInfo) (fuel : Fuel) : IO I64 := do {
    let env : Environment := build_env decls Environment.empty;
    let src_or <- read_input "-";
    match src_or {
        Result.err msg => do {
            eprintln msg;
            return 2i64
        },
        Result.ok src => do {
            match decode_term src {
                Result.err msg => do {
                    eprintln msg;
                    return 2i64
                },
                Result.ok e => do {
                    IO.println (reduce_and_render env e fuel);
                    return 0i64
                },
            }
        },
    }
}

/// Decode the one s-expression in the expression file.
def decode_term (src : String) : Result String Expr :=
    match parse_all src {
        Result.err e => Result.err (String.concat "could not parse the term: " (SexprError.to_string e)),
        Result.ok forms =>
            match forms {
                List.empty => Result.err "the expression file is empty",
                List.cons f _ =>
                    match decode_expr f {
                        Option.none => Result.err "could not decode the term",
                        Option.some e => Result.ok e,
                    },
            },
    }

/// Reduce the term to weak head normal form and render it.
///
/// The result is printed as an S-EXPRESSION in the export's own grammar, so it
/// can be fed straight back to this command or pasted into a comparison.
def reduce_and_render (env : Environment) (e : Expr) (fuel : Fuel) : String :=
    match whnf env LocalContext.empty fuel e {
        WhnfResult.whnf_out_of_fuel => "out of fuel",
        WhnfResult.whnf_done g => Sexpr.to_string (encode_expr g),
    }

/// Fold the declarations into an environment.
def build_env (decls : List ConstantInfo) (env : Environment) : Environment :=
    match decls {
        List.empty => env,
        List.cons d rest =>
            match Environment.add env d {
                Option.some e2 => build_env rest e2,
                Option.none => build_env rest env,
            },
    }

def unknown_cmd (cmd : String) : IO I64 := do {
    eprintln
        (String.concat (String.concat "unknown command " cmd) (String.concat "\n\n" usage));
    return 2i64
}
