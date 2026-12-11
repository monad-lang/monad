/// The `mon` binary: parse argv, build the `App`, hand it to `run_app`.
///
/// Everything interesting lives in `lib::model` (the pure step) and
/// `lib::view` (the render). This file is the IO shell, and its only jobs are
/// the ones that must happen before the terminal is taken over.

use std::list {List.any}
use tui::tui {App, run_app}
use tui::types {Event}
use mon::model {Model, Msg}
use mon::view {Model.view}

/// The frame clock: one sample per second, the plan's default.
def tick_ms : I64 := 1000

/// Turn a raw terminal event into `mon`'s message.
def on_event (e : Event) : Msg :=
    Msg.event e

/// The app record `run_app` folds.
def app (initial : Model) : App Model Msg :=
    // Bound with an annotation: a bare record literal in argument position
    // is the documented miscompile (AGENTS.md gotchas).
    let a : App Model Msg := App.app
        initial
        on_event
        Model.update
        Model.view
        tick_ms in
    a

/// `--version` is the only flag honoured so far. Every other argument is
/// accepted and ignored, so a caller that passes `--tree` before Phase 2 gets
/// a working `mon` instead of an error about a flag it will soon support.
def wants_version (args : List String) : Bool :=
    List.any (fn (a : String) => String.beq a "--version") args

def main (args : List String) : IO I64 := do {
    if wants_version args
    then do {
        IO.write_stdout "mon 0.1.0\n";
        return 0
    }
    else do {
        // The first sample runs BEFORE the terminal is taken over, so the
        // user sees a populated table on the first frame rather than a header
        // with no rows for a whole tick. A failed first sample is not fatal:
        // `mon` still opens and the status line says why, which beats
        // refusing to start because one procfs read lost a race.
        let first <- Model.sample_once;
        let initial := Model.apply_sample (Model.init 24 80) first;
        // The real size arrives through `Event.resize` on the first frame;
        // 24x80 is only the initial value, so a first paint before the
        // terminal is measured is not a crash.
        let _ <- run_app (app initial);
        return 0
    }
}
