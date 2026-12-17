// `monad eval`'s entry point: the filesystem main module, the shared
// recipe, and the legacy text vocabulary `cli` and weaver's `monad_eval`
// tool print. Kept in its own module (not `lib::run`) so the wasm engine
// never reaches the disk loader: `/try` imports `eval::run` directly.

use lang::mote {Mote.policy_of_path}
use lang::module {ElaboratedModules, elaborate_loaded_modules}
use lang::types {AffineMode, Identifier, ModulePath, TerminationMode}
use std::list {List.intercalate}
use lib::run {
    EvalBenchProgram, EvalFailure, EvalOptions, EvalStage, EvalTarget,
    Eval.lower_elaborated_for_bench, Eval.run_elaborated,
}

/// Evaluate a source file's root `main`; `Ok` is the text to print
/// (warnings included), `Err` is the staged failure with its diagnostics.
/// Byte-for-byte the vocabulary `lang::eval_run` printed before the
/// evaluator moved here, including the warning prefix on failures.
pub def Eval.run_file (file_path : String) (verbose : Bool) : IO (Result String String) :=
    Eval.run_file_limited (-1) (-1) file_path verbose

/// `run_file` with an explicit step budget and nesting cap; either `-1`
/// keeps that limit off (the CLI's own semantics). Weaver's `monad_eval`
/// passes finite ones: a non-terminating snippet then reports the evaluator's
/// `out of fuel` as a tool error instead of pinning the turn fiber forever,
/// and a deep one reports `recursion too deep` instead of exhausting the
/// native stack.
pub def Eval.run_file_limited (fuel : I64) (depth_limit : I64) (file_path : String) (verbose : Bool) : IO (Result String String) := do {
    let em_r <- elaborate_loaded_modules file_path false verbose;
    match em_r {
        Result.err e =>
            IO.pure (Result.err
                (String.concat "FAILED at stage: load (could not load dependencies: "
                    (String.concat e ")"))),
        Result.ok em => do {
            let policies <- Mote.policy_of_path (Path.unsafe file_path);
            run_elaborated_main em policies fuel depth_limit file_path verbose;
        },
    }
}

/// The `Result.ok` half of `Eval.run_file_limited`, split out so the policy
/// `Pair` is destructured in a DEF body rather than as a `match` arm inside a
/// `do` block (a shape the checker handles badly).
def run_elaborated_main (em : ElaboratedModules) (policies : Pair AffineMode TerminationMode)
    (fuel : I64) (depth_limit : I64) (file_path : String) (verbose : Bool)
    : IO (Result String String) :=
    match policies {
        Pair.pair mode term_mode => do {
            let options : EvalOptions :=
                { fuel := fuel, depth_limit := depth_limit, affine := mode,
                    termination := term_mode, label := file_path, verbose := verbose,
                    want_type := false, require_entry := false };
            let target : EvalTarget :=
                { root := "main", context_path := ModulePath.mk [Identifier.id "main"] };
            let r <- Eval.run_elaborated em options target;
            match r {
                Result.ok s =>
                    IO.pure (Result.ok
                        (with_warnings s.warnings (String.concat "Eval result " s.debug_text))),
                Result.err e =>
                    IO.pure (Result.err (with_warnings e.warnings (legacy_failure e))),
            }
        },
    }

/// Load `file_path` and lower `root` without evaluating it, so a benchmark
/// can time `lang::core_eval.eval` with the load/typecheck/elaborate/lower
/// setup amortized out. Native only: this module is the filesystem entry
/// and is never reachable from the wasm engine.
pub def Eval.lower_file_for_bench (file_path : String) (root : String) (verbose : Bool)
    : IO (Result String EvalBenchProgram) := do {
    let em_r <- elaborate_loaded_modules file_path false verbose;
    match em_r {
        Result.err e =>
            IO.pure (Result.err
                (String.concat "could not load " (String.concat file_path (String.concat ": " e)))),
        Result.ok em =>
            IO.pure (Eval.lower_elaborated_for_bench em root
                (ModulePath.mk [Identifier.id "main"])),
    }
}

/// The staged failure lines `monad eval` has always printed.
def legacy_failure (e : EvalFailure) : String :=
    match e.stage {
        EvalStage.eval_stage_typecheck =>
            String.concat "FAILED at stage: typecheck (target file did not typecheck cleanly)\n"
                e.message,
        EvalStage.eval_stage_elaborate => wrapped "elaborate" e.message,
        EvalStage.eval_stage_lower => wrapped "lower" e.message,
        EvalStage.eval_stage_eval => wrapped "eval" e.message,
        EvalStage.eval_stage_load => wrapped "load" e.message,
        _ => wrapped "lower" e.message,
    }

def wrapped (stage : String) (message : String) : String :=
    String.concat "FAILED at stage: "
        (String.concat stage (String.concat " (" (String.concat message ")")))

/// Prefix each warning with `warning: ` and prepend the block, matching
/// `lang::eval_run`'s `with_warnings`.
def with_warnings (warnings : List String) (text : String) : String :=
    match warnings {
        List.empty => text,
        List.cons _ _ =>
            String.concat
                (List.intercalate "\n"
                    (List.map (fn (w : String) => String.concat "warning: " w) warnings))
                (String.concat "\n" text),
    }
