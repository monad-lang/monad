/// The `llm` command: load a checkpoint and report what it contains.
///
/// Deliberately NOT the generation loop yet: `forward.mo` is the increment that
/// makes this a text generator, and a `main` that claimed to generate before
/// the forward pass existed would be the kind of thing that looks finished.
///
///   monad run motes/llm -- <dir>
use std::io {IO.println}
use std::path {Path}

use lib::model {Model, ModelError, Model.load}

def main (args : List String) : IO Unit :=
    match List.last args {
        Option.none => IO.println "usage: llm <checkpoint-dir>",
        Option.some dir => load_and_describe dir,
    }

def load_and_describe (dir : String) : IO Unit := do {
    let m <- Model.load (Path.unsafe dir);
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
