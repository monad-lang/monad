/// `mon`'s pure behaviour, folded without a terminal.
///
/// This is the payoff of keeping `update` free of `IO`: every case below
/// feeds `Msg`s to `Model.update` and asserts on the resulting model and
/// `Cmd`, so the loop's decisions are testable with no pty, no /proc and no
/// sampler.
///
/// ONE SYNTAX HAZARD, pinned by `test_constructor_application_needs_parens`
/// below: a constructor application whose argument is ITSELF a constructor
/// application must be parenthesized (`Option.some (Dialog.confirm "x")`).
/// Written without the parens it parses, type-checks, and then MISCOMPILES --
/// the self-hosted backend emitted a program that exited 0 having printed
/// nothing, while the Rust host rejected the same shape with "expected a
/// function type". This cost a driver crash with no diagnostic; the parens
/// are not cosmetic.
///
/// The render cases call `Model.view` -- also pure -- and walk the widget
/// tree for its labels. Asserting on the TREE rather than on a rendered
/// `Screen` is deliberate for Phase 0: the placeholder is three labels, so
/// a tree walk tests exactly what is written, and the screen-level
/// assertions the plan asks for arrive with the real panels (where layout
/// and width matter).

use std::list {List.any}
use tui::tui {Cmd}
use tui::types {Event, Key, LayoutSize}
use tui::widget {Widget, SizedWidget, LeafWidget}
use lib::model {Dialog, Model, Msg, Snapshot}
use lib::view {Model.view}

/// Fold a list of messages through `update`, returning the final model and
/// the LAST command any step produced. `Cmd` has no `Bool` instance, so the
/// last one is how a test sees `Cmd.quit` without matching every step.
def fold (start : Model) (msgs : List Msg) : Pair Model (Cmd Msg) :=
    fold_go (Pair.pair start Cmd.none) msgs

/// Written out rather than `List.foldl` (not in this stdlib) or
/// `Foldable.foldl` (a class method, not reachable without an instance in
/// scope). Two lines is cheaper than the detour.
#[terminating msgs]
def fold_go (acc : Pair Model (Cmd Msg)) (msgs : List Msg) : Pair Model (Cmd Msg) :=
    match msgs {
        List.empty => acc,
        List.cons msg rest => fold_go (step acc msg) rest
    }

def step (acc : Pair Model (Cmd Msg)) (msg : Msg) : Pair Model (Cmd Msg) :=
    match acc {
        Pair.pair m _ =>
            let r : Pair Model (Cmd Msg) := Model.update m msg in
            r
    }

/// `Cmd` is a type with an `IO` payload, so identity comparison is not
/// meaningful; each case asks the specific shape it cares about.
def is_quit (c : Cmd Msg) : Bool :=
    match c {
        Cmd.quit => true,
        _ => false
    }

def is_none (c : Cmd Msg) : Bool :=
    match c {
        Cmd.none => true,
        _ => false
    }

def initial : Model :=
    Model.init 24 80

// ─── quit ────────────────────────────────────────────────────────────

/// `q` quits. This is the plan's Phase 0 acceptance case.
#[test]
def test_q_quits : Bool :=
    match Model.update initial (Msg.event (Event.key (Key.char "q"))) {
        Pair.pair _ c => is_quit c
    }

/// `Ctrl-C` quits too. It arrives as a KEY, not a signal: `term_ctl` op 0
/// turns ISIG off, so there is no SIGINT for a handler to catch.
#[test]
def test_ctrl_c_quits : Bool :=
    match Model.update initial (Msg.event (Event.key (Key.ctrl "c"))) {
        Pair.pair _ c => is_quit c
    }

/// `Msg.quit` is the direct route, for a `Cmd` that decides to exit.
#[test]
def test_explicit_quit_msg_quits : Bool :=
    match Model.update initial Msg.quit {
        Pair.pair _ c => is_quit c
    }

/// An ordinary key does NOT quit. Without this, a test that passes by
/// accident on a too-eager matcher would hide a real regression.
#[test]
def test_ordinary_key_does_not_quit : Bool :=
    match Model.update initial (Msg.event (Event.key (Key.char "x"))) {
        Pair.pair _ c => is_none c
    }

// ─── tick ────────────────────────────────────────────────────────────

/// Each tick increments the counter -- the plan's other Phase 0 case, and
/// the only evidence the frame clock is running.
#[test]
def test_tick_increments : Bool :=
    match Model.update initial (Msg.event Event.tick) {
        Pair.pair m _ => I64.beq m.ticks 1
    }

/// Folding three ticks lands on 3, so the counter composes rather than
/// being reset by each step.
#[test]
def test_three_ticks_fold_to_three : Bool :=
    match fold initial [Msg.event Event.tick, Msg.event Event.tick, Msg.event Event.tick] {
        Pair.pair m _ => I64.beq m.ticks 3
    }

/// A tick does not quit.
#[test]
def test_tick_does_not_quit : Bool :=
    match Model.update initial (Msg.event Event.tick) {
        Pair.pair _ c => is_none c
    }

// ─── resize ──────────────────────────────────────────────────────────

/// A resize updates the model's size and nothing else.
#[test]
def test_resize_records_the_size : Bool :=
    match Model.update initial (Msg.event (Event.resize 40 120)) {
        // Annotated before the two reads: a `match` binder's type is still a
        // metavariable when the affine check runs, so `Copy Model` is not
        // consulted and two projections read as two uses of one affine
        // binder. Naming the type makes the instance resolution happen.
        Pair.pair m _ =>
            let mm : Model := m in
            I64.beq mm.rows 40 && I64.beq mm.cols 120
    }

// ─── sampling ────────────────────────────────────────────────────────

/// A sample lands in the model, so the view can stop drawing "no sample
/// yet". The payload is empty in Phase 0; what is being tested is that the
/// message is stored rather than dropped.
#[test]
def test_sampled_is_stored : Bool :=
    match Model.update initial (Msg.sampled (snapshot_at 7)) {
        Pair.pair m _ =>
            match m.snapshot {
                Option.none => false,
                Option.some s => match s { { taken_ns, .. } => I64.beq taken_ns 7 }
            }
    }

def snapshot_at (ns : I64) : Snapshot :=
    let s : Snapshot := { taken_ns := ns } in
    s

/// A sample does not quit.
#[test]
def test_sampled_does_not_quit : Bool :=
    match Model.update initial (Msg.sampled (snapshot_at 7)) {
        Pair.pair _ c => is_none c
    }

// ─── dialogs ─────────────────────────────────────────────────────────

/// While a dialog is open, `q` is NOT a quit: the dialog owns input, so a
/// key that would otherwise exit must be consumed or a confirmation could
/// be dismissed by typing.
#[test]
def test_a_dialog_swallows_q : Bool :=
    match Model.update (Model.with_dialog initial (Option.some (Dialog.confirm "sure?")))
        (Msg.event (Event.key (Key.char "q"))) {
        Pair.pair _ c => is_none c
    }

/// `Esc` closes the dialog and, on that same key, does not quit.
#[test]
def test_escape_closes_the_dialog : Bool :=
    let m := Model.with_dialog initial (Option.some (Dialog.confirm "sure?")) in
    match Model.update m (Msg.event (Event.key Key.escape)) {
        Pair.pair m2 c =>
            is_none c
                && match m2.dialog { Option.none => true, _ => false }
    }

// ─── the status line ─────────────────────────────────────────────────

/// A status message survives until the next ordinary keypress, which
/// clears it -- a status bar that kept a stale error forever would be
/// worse than none.
#[test]
def test_an_ordinary_key_clears_the_status : Bool :=
    let m := Model.with_status initial "SIGTERM -> 1 ok" in
    match Model.update m (Msg.event (Event.key (Key.char "x"))) {
        Pair.pair m2 _ => match m2.status { Option.none => true, _ => false }
    }

// ─── a parser/codegen hazard, pinned ─────────────────────────────────

/// A nested constructor application must be parenthesized. See this file's
/// header: unparenthesized, the program type-checks and then runs as if the
/// `Option.some` arm vanished. This asserts the SHAPE THAT WORKS produces a
/// real `some`, so a reader has the working spelling next to the warning.
#[test]
def test_constructor_application_needs_parens : Bool :=
    let d : Option Dialog := Option.some (Dialog.confirm "sure?") in
    match d {
        Option.some x =>
            match x {
                Dialog.confirm prompt => String.beq prompt "sure?",
                _ => false
            },
        Option.none => false
    }

// ─── the view ────────────────────────────────────────────────────────

/// Collect every label in a widget tree, in draw order.
#[terminating]
def labels (w : Widget) : List String :=
    match w {
        Widget.leaf kind => leaf_labels kind,
        Widget.decorator _ child => labels child,
        Widget.row children => child_labels children,
        Widget.column children => child_labels children,
        Widget.stack children => child_labels (stack_sized children)
    }

/// `stack` children are bare `Widget`s while `row`/`column` children are
/// `SizedWidget`s; this adapts the former to the walk below rather than
/// duplicating it.
def stack_sized (children : List Widget) : List SizedWidget :=
    match children {
        List.empty => List.empty,
        List.cons w rest =>
            List.cons ({ size := LayoutSize.fixed 1, widget := w } : SizedWidget)
                (stack_sized rest)
    }

/// `List.concatMap` does not exist in this stdlib (only the `Foldable`
/// class), so the concatenation is written out: walk each child, then
/// `List.append` the results.
#[terminating]
def child_labels (children : List SizedWidget) : List String :=
    match children {
        List.empty => List.empty,
        List.cons sw rest =>
            List.append (labels sw.widget) (child_labels rest)
    }

/// Only the `label` leaf is used by this view; the others contribute no
/// text, which keeps the walk total rather than partial.
def leaf_labels (kind : LeafWidget) : List String :=
    match kind {
        LeafWidget.label text => [text],
        _ => List.empty
    }

/// The title carries the tick count, so a screenshot shows the loop is
/// alive.
#[test]
def test_the_title_shows_the_tick_count : Bool :=
    let m := fold initial [Msg.event Event.tick, Msg.event Event.tick] in
    match m {
        Pair.pair m2 _ => List.any (fn (s : String) => String.contains s "2 ticks") (labels (Model.view m2))
    }

/// With no sample, the body says so instead of drawing zeroes as if they
/// were measurements.
#[test]
def test_the_body_says_there_is_no_sample_yet : Bool :=
    List.any (fn (s : String) => String.contains s "no sample yet") (labels (Model.view initial))

/// The status line defaults to the quit hint, which is the one key a new
/// user needs.
#[test]
def test_the_status_hints_at_quitting : Bool :=
    List.any (fn (s : String) => String.contains s "q quit") (labels (Model.view initial))
