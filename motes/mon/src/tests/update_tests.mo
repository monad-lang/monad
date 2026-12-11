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
/// tree. What a walk can assert is the TEXT the tree carries: the title's
/// sample count, the status line's hints, and the table's column headers.
/// Asserting on a rendered `Screen` instead would additionally pin layout
/// (column widths, clipping), which is `table_tests.mo`'s job in `tui` --
/// duplicating it here would fail twice for one defect and in the less
/// informative place.

use std::list {List.any}
use tui::tui {Cmd}
use tui::types {Event, Key, LayoutSize}
use tui::widget {Widget, SizedWidget, LeafWidget}
use tui::widgets::table {TableState}
use system::proc {Comm, Pid, ProcStat, Process}
use lib::model {Dialog, Model, Msg, Snapshot, SortKey, rows_of, sort_procs}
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

/// A tick asks for a SAMPLE: the model is unchanged and the answer is a
/// `Cmd.perform`, which is the whole point of the pure-step design -- the
/// read is described here and performed by the loop.
#[test]
def test_tick_asks_for_a_sample : Bool :=
    match Model.update initial (Msg.event Event.tick) {
        Pair.pair m c => I64.beq m.samples 0 && is_perform c
    }

/// `Cmd.perform` and `Cmd.inspect` are the two IO-carrying commands, and a
/// sample must be `perform`: `inspect` is the cheap-poll variant that skips
/// the repaint, which would leave the table showing the previous sample.
def is_perform (c : Cmd Msg) : Bool :=
    match c {
        Cmd.perform _ => true,
        _ => false
    }

/// A tick does not quit.
#[test]
def test_tick_does_not_quit : Bool :=
    match Model.update initial (Msg.event Event.tick) {
        Pair.pair _ c => Bool.not (is_quit c)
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

/// A sample lands in the model and counts once, so the title can prove the
/// loop is running.
#[test]
def test_sampled_is_stored : Bool :=
    match Model.update initial (Msg.sampled (snapshot_at 7 [p1])) {
        Pair.pair m _ =>
            let mm : Model := m in
            I64.beq mm.samples 1 && (match mm.snapshot {
                Option.none => false,
                Option.some s => match s { { taken_ns, .. } => I64.beq taken_ns 7 }
            })
    }

/// A sample does not quit.
#[test]
def test_sampled_does_not_quit : Bool :=
    match Model.update initial (Msg.sampled (snapshot_at 7 [p1])) {
        Pair.pair _ c => is_none c
    }

/// A FAILED sample is a status line, not a panic and not an empty snapshot:
/// a machine with one vanished pid is not a machine with no processes.
#[test]
def test_a_failed_sample_is_reported_and_keeps_the_old_one : Bool :=
    match Model.update (Model.apply_sample initial (Msg.sampled (snapshot_at 7 [p1])))
        (Msg.sample_failed "sampler: read /proc/1/stat: read") {
        Pair.pair m _ =>
            let mm : Model := m in
            I64.beq mm.samples 1
                && (match mm.status { Option.none => false, Option.some t => String.contains t "sampler" })
    }

/// A sample builds one table row per process, and the row's KEY is the pid
/// -- that is what makes the selection survive a re-sort. The default sort is
/// CPU descending, so the busiest (`p2`, 50 ticks) leads and the table's
/// selection starts on it.
#[test]
def test_a_sample_builds_a_row_per_process : Bool :=
    match Model.update initial (Msg.sampled (snapshot_at 7 [p1, p2])) {
        Pair.pair m _ =>
            let mm : Model := m in
            I64.beq (TableState.row_count mm.table) 2
                && (match TableState.key mm.table {
                    Option.some k => String.beq k "200",
                    Option.none => false
                })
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

/// Every leaf the view can put on screen contributes its text. The `table`
/// arm yields its column HEADERS, which is what a tree walk can honestly
/// assert about a table -- the body is the widget's business and
/// `tui`'s `table_tests.mo` owns it.
def leaf_labels (kind : LeafWidget) : List String :=
    match kind {
        LeafWidget.label text => [text],
        LeafWidget.table st => column_titles st 0,
        _ => List.empty
    }

/// The header of each column, in order.
#[terminating]
def column_titles (st : TableState) (i : I64) : List String :=
    if I64.lt i (TableState.column_count st)
    then List.cons (TableState.header_text st i) (column_titles st (I64.add i 1))
    else List.empty

/// The title carries the SAMPLE count, so a screenshot shows the loop is
/// alive and how much it has read.
#[test]
def test_the_title_shows_the_sample_count : Bool :=
    let m := Model.apply_sample initial (Msg.sampled (snapshot_at 7 [p1])) in
    List.any (fn (s : String) => String.contains s "1 samples") (labels (Model.view m))

/// Before any sample the table still draws its HEADER, so the user sees the
/// columns they are waiting for rather than an error or a blank box.
#[test]
def test_the_table_header_is_drawn_before_any_sample : Bool :=
    List.any (fn (s : String) => String.contains s "COMMAND") (labels (Model.view initial))

/// The status line carries the key hints, which is the one thing a new user
/// needs. `StatusBar` renders a hint as `key:what` (short enough that four
/// fit on an 80-column bar), so the assertion names that form rather than the
/// prose it reads as.
#[test]
def test_the_status_hints_at_quitting : Bool :=
    List.any (fn (s : String) => String.contains s "q:quit") (labels (Model.view initial))

// ─── fixtures ────────────────────────────────────────────────────────
//
// Built by hand rather than parsed from /proc: these tests are about the
// MODEL's decisions (sorting, selection, row building), and a real capture
// would make them depend on what the CI machine happens to be running.
// `motes/system/src/proc_tests.mo` is where the parser is held to real text.

/// A process with just enough set for the columns and the sort keys.
def proc_of (pid : I64) (comm : String) (utime : I64) (rss : I64) (threads : I64) : Process :=
    let st : ProcStat := {
        pid := mk_pid pid,
        comm := comm,
        state := "R",
        ppid := mk_pid 1,
        utime := utime,
        stime := 0,
        cutime := 0,
        cstime := 0,
        priority := 20,
        nice := 0,
        threads := threads,
        starttime := 0,
        vsize := 0,
        rss := rss
    } in
    let p : Process := { pid := mk_pid pid, stat := st, status := Option.none } in
    p

/// A `Pid` for a fixture. `system::proc`'s `Pid` is a newtype over `I64` with
/// no public named constructor, but its field is reachable from another module
/// by a struct literal, which is the shortest honest route: the parse path
/// (`Pid.of_string`) exists to REJECT non-numeric text, and a fixture has
/// nothing to reject.
def mk_pid (v : I64) : Pid :=
    let p : Pid := { value := v } in
    p

def p1 : Process := proc_of 100 "alpha" 5 2000 3

def p2 : Process := proc_of 200 "beta" 50 100 1

def p3 : Process := proc_of 50 "gamma" 1 900 7

def snapshot_at (ns : I64) (procs : List Process) : Snapshot :=
    let s : Snapshot := { taken_ns := ns, procs := procs } in
    s

// ─── sorting ─────────────────────────────────────────────────────────

/// Descending CPU ticks puts the busiest first -- the default `htop` has, and
/// the one a user looking for what is burning the machine expects.
#[test]
def test_cpu_sorts_busiest_first : Bool :=
    let sorted : List Process := sort_procs SortKey.cpu false [p1, p2, p3] in
    match sorted {
        List.cons first _ => String.beq (Comm.text (Process.name first)) "beta",
        List.empty => false
    }

/// Ascending inverts the whole comparator rather than just the top row, so
/// the quietest comes first and the busiest last.
#[test]
def test_ascending_cpu_puts_the_quietest_first : Bool :=
    let sorted : List Process := sort_procs SortKey.cpu true [p1, p2, p3] in
    match sorted {
        List.cons first _ => String.beq (Comm.text (Process.name first)) "gamma",
        List.empty => false
    }

/// Memory sorts on the resident-page count.
#[test]
def test_mem_sorts_on_rss : Bool :=
    let sorted : List Process := sort_procs SortKey.mem false [p1, p2, p3] in
    match sorted {
        List.cons first _ => String.beq (Comm.text (Process.name first)) "alpha",
        List.empty => false
    }

/// Name sorts on the comm text.
#[test]
def test_name_sorts_alphabetically : Bool :=
    let sorted : List Process := sort_procs SortKey.name true [p1, p2, p3] in
    match sorted {
        List.cons first _ => String.beq (Comm.text (Process.name first)) "alpha",
        List.empty => false
    }

/// The sort is STABLE: two processes with equal CPU ticks keep their incoming
/// order. Without this a tie would reorder the table every frame, which
/// flickers.
#[test]
def test_equal_keys_keep_their_order : Bool :=
    let a : Process := proc_of 10 "first" 7 0 1 in
    let b : Process := proc_of 20 "second" 7 0 1 in
    let sorted : List Process := sort_procs SortKey.cpu false [a, b] in
    match sorted {
        List.cons one rest =>
            match rest {
                List.cons two _ =>
                    String.beq (Comm.text (Process.name one)) "first"
                        && String.beq (Comm.text (Process.name two)) "second",
                List.empty => false
            },
        List.empty => false
    }

/// A row per process, in sorted order, with the pid as the KEY.
#[test]
def test_rows_follow_the_sort : Bool :=
    let rows := rows_of SortKey.cpu false [p1, p2, p3] in
    match rows {
        List.cons first _ => String.beq first.key "200",
        List.empty => false
    }
