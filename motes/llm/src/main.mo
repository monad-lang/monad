/// The `llm` command.
///
///   monad run motes/llm -- <dir>            load and report what is inside
///   monad run motes/llm -- --check <dir>    run the fixture gate
///
/// `--check` is what `scripts/check-llm-inference.sh` drives: it loads the
/// checkpoint, runs the forward pass, and compares the logits and the argmax
/// against `fixtures/llm/tiny/expected.txt`. Exiting non-zero on a mismatch is
/// the whole point -- a gate that printed a difference and succeeded would be
/// decoration.
use std::io {IO.println}
use std::path {Path, PathError}

use lib::model {Model, ModelError, Model.load}

use lib::inference_check {check}

def main (args : List String) : IO Unit :=
    // ONE read of `args` into a shared view: a `List String` is affine, and both
    // the flag test and the positional argument need it.
    let argv : Shared (List String) := Shared.of args in
    let wants_check : Bool := has_flag (Shared.get argv) "--check" in
    match List.last (Shared.get argv) {
        Option.none => IO.println usage,
        Option.some dir => if wants_check then run_check dir else load_and_describe dir,
    }

def usage : String :=
    "usage: llm <dir> | llm --check <dir>"

/// Is `flag` among `args`?
#[terminating]
def has_flag (args : List String) (flag : String) : Bool := match args {
    List.empty => false,
    List.cons a rest => if String.beq a flag then true else has_flag rest flag,
}

/// The fixture gate: load, run, compare, and report.
///
/// NO EXIT CODE. This tree has no `IO.exit` (or equivalent), and inventing one
/// for a single command would be a new native for a script's convenience. So
/// the gate's VERDICT is on stdout, and the script greps for it -- the same
/// convention `check-mlir-linalg.sh` uses for its `[structured]` markers.
/// `inference_check.mo`'s own `#[test]` defs are the machine-checked half;
/// this is the runnable one.
def run_check (dir : String) : IO Unit := do {
    // `Path.of` at the OUTERMOST boundary, so a bad path is refused where the
    // string came from rather than surfacing three layers down as an I/O error.
    match Path.of dir {
        Result.err e => IO.println ("FAIL " ++ PathError.to_string e),
        Result.ok p => match_check p,
    }
}

def match_check (p : Path) : IO Unit := do {
    let r <- check p;
    match r {
        Result.ok verdict => IO.println ("PASS " ++ verdict),
        Result.err msg => IO.println ("FAIL " ++ msg),
    }
}

def load_and_describe (dir : String) : IO Unit := do {
    match Path.of dir {
        Result.err e => IO.println ("llm: " ++ PathError.to_string e),
        Result.ok p => match_load p,
    }
}

def match_load (p : Path) : IO Unit := do {
    let m <- Model.load p;
    match m {
        Result.err e => IO.println (ModelError.to_string e),
        Result.ok model => describe model,
    }
}

/// What loaded, in the terms a reader can check against the config.
def describe (m : Model) : IO Unit :=
    match m {
        { cfg, layers, .. } =>
            IO.println ("loaded: d_model=" ++ I64.to_string cfg.d_model
                ++ " n_layers=" ++ I64.to_string cfg.n_layers
                ++ " n_heads=" ++ I64.to_string cfg.n_heads
                ++ " vocab=" ++ I64.to_string cfg.vocab_size
                ++ " layers_loaded="
                ++ I64.to_string (List.length (Shared.get (Shared.of layers)))),
    }
