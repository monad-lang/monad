// The Elm fold, over a write-logging mock monad and a mock host.
//
// These are `motes/oak/src/tests/app_tests.mo`'s tests, ported here when the
// fold moved (Canopy Phase 0), plus the `extension` coverage the third type
// parameter needs. They are generic over `View`/`Sub`/`X` by construction,
// which is the point of the extraction: the same fold serves Oak's HTML view
// and Canopy's element tree.
//
// The mock monad and its helpers are prefixed `AppM`/`app_`.

use lib::command {Command}
use lib::host {Host}
use lib::program {
    Program, Program.init, Program.run_batch, Program.step, Program.view, Program.with_subs,
}

// ═══ A write-logging base monad ═══

type AppM A {
    app_m (log : List String) (a : A)
}

def app_pure {A : Type} (a : A) : AppM A :=
    AppM.app_m List.empty a

def app_bind_run {A : Type} {B : Type} (f : A -> AppM B) (log : List String) (a : A) : AppM B :=
    match f a {
        AppM.app_m log2 b => AppM.app_m (List.append log log2) b
    }

pub instance Monad AppM {
    def pure (a : A) : AppM A := app_pure a
    def bind (ma : AppM A) (f : A -> AppM B) : AppM B :=
        match ma { app_m log a => app_bind_run f log a }
}

def app_log {A : Type} (m : AppM A) : List String :=
    match m { AppM.app_m log _ => log }

// ═══ The mock host and app ═══

// An effect is one word: "silent" produces no message, anything else logs
// itself and produces `done:<effect>`.
def effect_run (effect : String) : AppM (Option String) :=
    if String.beq effect "silent"
    then AppM.app_m (List.cons "effect:silent" List.empty) Option.none
    else AppM.app_m
        (List.cons (String.concat "effect:" effect) List.empty)
        (Option.some (String.concat "done:" effect))

def app_mock_host : Host AppM String String :=
    Host.host effect_run

def log_add (log : List String) (s : String) : List String :=
    List.append log (List.cons s List.empty)

// The model is the log; the view is the log rendered as one string; there are
// no subscriptions and the host vocabulary is `String`. `extension` carries a
// string, which is enough to prove it is inert and to prove the payload
// survives.
def app_update (log : List String) (m : String) : Pair (List String) (Command String String String) :=
    if String.beq m "dispatch"
    then Pair.pair (log_add log "dispatch") (Command.dispatch "next")
    else if String.beq m "effect"
    then Pair.pair (log_add log "effect") (Command.perform "effect")
    else if String.beq m "silent"
    then Pair.pair (log_add log "silent") (Command.perform "silent")
    else if String.beq m "quit"
    then Pair.pair (log_add log "quit") Command.quit
    else if String.beq m "batch-effect"
    then Pair.pair (log_add log "batch-effect")
        (Command.batch [Command.perform "effect", Command.dispatch "next"])
    else if String.beq m "batch-quit"
    then Pair.pair (log_add log "batch-quit")
        (Command.batch [Command.perform "effect", Command.quit, Command.perform "late"])
    else if String.beq m "batch-inert"
    then Pair.pair (log_add log "batch-inert")
        (Command.batch [
            Command.after 10i64 "x", Command.after_render "effect", Command.none
        ])
    else if String.beq m "extend"
    then Pair.pair (log_add log "extend") (Command.extension "host-owned")
    else if String.beq m "batch-extend"
    then Pair.pair (log_add log "batch-extend")
        (Command.batch [Command.extension "host-owned", Command.perform "effect"])
    else Pair.pair (log_add log m) Command.none

// `View := List String` and `Sub := String`: trunk never inspects either.
def app_view (log : List String) : List String :=
    log

// `Sub` is pinned by `Program.with_subs`: `Program.app` has no subscription
// type of its own to infer from, and the Rust host rejects the leftover
// variable. Two parameters, then; `View` and `X` are inferred.
def app_under_test : Program (List String) String String (List String) String String :=
    Program.with_subs List.empty app_update app_view (fn (_s : List String) => List.empty)

// ═══ Reading the result back ═══

def app_run (msgs : List String) : AppM (Pair (List String) Bool) :=
    Program.run_batch app_under_test app_mock_host List.empty msgs

def pair_log (p : Pair (List String) Bool) : List String :=
    match p { Pair.pair log _ => log }

def pair_quit (p : Pair (List String) Bool) : Bool :=
    match p { Pair.pair _ quit => quit }

def app_result_log (msgs : List String) : List String :=
    match app_run msgs { AppM.app_m _ p => pair_log p }

def app_result_quit (msgs : List String) : Bool :=
    match app_run msgs { AppM.app_m _ p => pair_quit p }

def app_effects (msgs : List String) : List String :=
    app_log (app_run msgs)

#[terminating]
def app_strs_eq (a : List String) (b : List String) : Bool :=
    match a {
        List.empty => List.length b == 0,
        List.cons x xs => match b {
            List.empty => false,
            List.cons y ys => String.beq x y && app_strs_eq xs ys
        }
    }

def cmd_is_none (c : Command String String String) : Bool :=
    match c { Command.none => true, _ => false }

// ═══ The ported fold tests ═══

#[test]
def test_message_order : Bool :=
    app_strs_eq (app_result_log ["a", "b"]) ["a", "b"]
    && Bool.not (app_result_quit ["a", "b"])
    && app_strs_eq (app_effects ["a", "b"]) List.empty

#[test]
def test_deferred_dispatch_drains : Bool :=
    app_strs_eq (app_result_log ["a", "dispatch", "b"]) ["a", "dispatch", "b", "next"]
    && app_strs_eq (app_effects ["a", "dispatch", "b"]) List.empty

#[test]
def test_dispatch_keeps_source_order : Bool :=
    app_strs_eq (app_result_log ["dispatch", "dispatch"]) ["dispatch", "dispatch", "next", "next"]

#[test]
def test_perform_folds_current_batch : Bool :=
    app_strs_eq (app_result_log ["effect", "z"]) ["effect", "done:effect", "z"]
    && app_strs_eq (app_effects ["effect", "z"]) ["effect:effect"]

#[test]
def test_perform_none : Bool :=
    app_strs_eq (app_result_log ["silent", "z"]) ["silent", "z"]
    && app_strs_eq (app_effects ["silent", "z"]) ["effect:silent"]

#[test]
def test_quit_stops_batch : Bool :=
    app_strs_eq (app_result_log ["quit", "after"]) ["quit"]
    && app_result_quit ["quit", "after"]
    && app_strs_eq (app_effects ["quit", "after"]) List.empty

#[test]
def test_empty_batch : Bool :=
    app_strs_eq (app_result_log List.empty) List.empty
    && Bool.not (app_result_quit List.empty)

#[test]
def test_batch_runs_effects_then_dispatches : Bool :=
    app_strs_eq (app_result_log ["batch-effect"]) ["batch-effect", "done:effect", "next"]
    && app_strs_eq (app_effects ["batch-effect"]) ["effect:effect"]

#[test]
def test_batch_quit_stops_later_commands : Bool :=
    app_strs_eq (app_result_log ["batch-quit"]) ["batch-quit"]
    && app_result_quit ["batch-quit"]
    // The effect BEFORE `quit` still ran; the one after it did not.
    && app_strs_eq (app_effects ["batch-quit"]) ["effect:effect"]

#[test]
def test_batch_inert_commands : Bool :=
    app_strs_eq (app_result_log ["batch-inert", "z"]) ["batch-inert", "z"]
    && Bool.not (app_result_quit ["batch-inert", "z"])

#[test]
def test_step_is_pure : Bool :=
    let p : Pair (List String) (Command String String String) :=
        Program.step app_under_test List.empty "a" in
    match p {
        Pair.pair log cmd => app_strs_eq log ["a"] && cmd_is_none cmd
    }

#[test]
def test_init : Bool :=
    app_strs_eq (Program.init app_under_test) List.empty

#[test]
def test_view_is_the_programs_own_view : Bool :=
    app_strs_eq (Program.view app_under_test ["a", "b"]) ["a", "b"]

// ═══ `extension`: the host-owned command ═══

// A lone extension is inert: the model still advances, nothing is performed.
#[test]
def test_extension_is_inert : Bool :=
    app_strs_eq (app_result_log ["extend", "z"]) ["extend", "z"]
    && app_strs_eq (app_effects ["extend", "z"]) List.empty

// Inside a batch it neither stops nor reorders its siblings.
#[test]
def test_extension_inside_a_batch : Bool :=
    app_strs_eq (app_result_log ["batch-extend"]) ["batch-extend", "done:effect"]
    && app_strs_eq (app_effects ["batch-extend"]) ["effect:effect"]

// The payload is the host's: the pure fold must not consume it, so a program
// whose ONLY command is an extension still folds to quiescence.
#[test]
def test_extension_does_not_quit_or_dispatch : Bool :=
    Bool.not (app_result_quit ["extend"]) && app_strs_eq (app_result_log ["extend"]) ["extend"]
