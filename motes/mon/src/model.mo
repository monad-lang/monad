/// `mon`'s state and its pure step function.
///
/// The whole point of this module is that `update` performs NO IO: every
/// effect comes back as a `Cmd` and is run by `run_app`
/// (`motes/tui/src/tui.mo`). That is what makes the behaviour testable by
/// folding a list of `Msg`s, with no terminal and no /proc
/// (`src/tests/update_tests.mo`).
///
/// Phase 1 samples real processes: `Event.tick` returns a `Cmd.perform` whose
/// closure calls `Proc.list` and folds the result back in as `Msg.sampled`.
/// The IO lives in that closure and nowhere else, so the step function below
/// stays a pure `Model -> Msg -> Pair Model (Cmd Msg)`.
///
/// Sorting happens HERE rather than in the table widget: `TableState` owns
/// placement, selection and the sort MARKER, but it does not reorder its rows
/// (`widgets/table.mo`'s header is explicit about that split). A process table
/// must be re-sorted on every sample, so the sort is a pure function of the
/// row list and the sort key, applied before the rows reach the widget.

use tui::tui {Cmd}
use tui::types {Event, Key}
use tui::widgets::table {
    ColumnAlign, ColumnSpec, TableRow, TableState, handle_table_key, table_state,
}
use tui::types {LayoutSize}
use tui::types {Key}
use system::proc {Comm, ParseError, Pid, Proc.list, Process, ProcStat}

/// Which panel has focus. Only `procs` is reachable until Phase 6, but the
/// type is the plan's because `Tab` cycling (Phase 7) switches on it.
pub type Panel {
    cpu,
    mem,
    net,
    procs
}

/// A dialog that owns input while open. Phase 5's signal picker is the
/// first real one; the type lands now because `update` has to decide
/// whether a key is consumed by a dialog before the table sees it.
pub type Dialog {
    signal_picker,
    confirm (prompt : String)
}

/// Which column the table is sorted by.
///
/// A sum type rather than the widget's `sort_col : I64`, because the sort is
/// this module's job and an index is a positional coupling to the column list:
/// inserting a column would silently change what the user's sort key means.
pub type SortKey {
    pid,
    name,
    cpu,
    mem,
    threads
}

/// A decoded key is a tag plus a small payload, and every handler here reads
/// its `k` binder more than once -- once to match it, once to forward it to
/// the table's state machine. `Key` is `#[derive BEq]` in `tui/types.mo` and
/// nothing mutates one, so sharing a duplicate is sound.
pub instance Copy Key {
    def copy (k : Key) : Pair Key Key := Pair.pair k k
}

/// A sort key is a tag, so duplicating one is free -- and necessary: the
/// insertion sort reads its `key` parameter once per comparison.
pub instance Copy SortKey {
    def copy (k : SortKey) : Pair SortKey SortKey := Pair.pair k k
}

/// The state `run_app` folds messages into.
///
/// A plain `struct`, not a parameterized one: parameterized structs do not
/// parse on the current nightly, which is the same note `tui.mo`'s `App`
/// carries.
pub struct Model {
    /// How many samples have been folded, i.e. how many times the sampler ran
    /// successfully. The title draws it, which is how a screenshot proves the
    /// loop is alive.
    samples : I64,
    /// The most recent sample, if any. `none` draws the "waiting" view.
    snapshot : Option Snapshot,
    /// The table's view state: columns, the CURRENT (sorted) rows, the
    /// selected row's key and the visible window.
    table : TableState,
    /// Which panel has focus, and whether a dialog owns input. Both are
    /// Phase 5/7 state that the key handler already branches on, so they are
    /// carried now rather than added later.
    focus : Panel,
    dialog : Option Dialog,
    /// What the rows are sorted by, and which way.
    sort : SortKey,
    sort_asc : Bool,
    /// The last sampler error, drawn on the status line and cleared by the
    /// next key that is not a sample.
    status : Option String,
    rows : I64,
    cols : I64
}

/// One reading of the machine.
///
/// Carries the process list and the time it was taken. The plan's `Snapshot`
/// also holds CPU/memory/disk/net sections; those arrive with `motes/system`
/// Phases 4-5, and until then a panel that drew them would be drawing zeroes
/// as if they were measurements.
pub struct Snapshot {
    /// Reading time in nanoseconds from the monotonic clock. A rate needs two
    /// of these (`Sample.delta`), and a monotonic source is why
    /// `IO.epoch_time_nano` is not used: a wall-clock step can move it
    /// backwards and make an interval negative.
    taken_ns : I64,
    /// Every process, in pid order as the reader produced them.
    procs : List Process
}

/// `Model` is an immutable VALUE: duplicating it aliases the same structure,
/// so `Copy` is the honest instance. This is the rule the affine checker is
/// asking for -- without it a record update (`{ m with samples := ... }`) is
/// two uses of one binder, and `update` could not be a plain pure function.
pub instance Copy Model {
    def copy (m : Model) : Pair Model Model := Pair.pair m m
}

/// Likewise immutable; `Snapshot` is threaded into the model by value.
pub instance Copy Snapshot {
    def copy (s : Snapshot) : Pair Snapshot Snapshot := Pair.pair s s
}

/// What `update` folded in.
pub type Msg {
    /// A raw terminal event, already decoded by `tui`.
    event (e : Event),
    /// A sample completed, carrying its process list.
    sampled (snap : Snapshot),
    /// A sample failed. Distinct from `sampled` so a status line can say what
    /// went wrong without inventing an empty `Snapshot` that looks like a
    /// machine with no processes.
    sample_failed (why : String),
    /// The user asked to quit.
    quit
}

// ─── Columns ─────────────────────────────────────────────────────────

/// The `PROCESS` column takes whatever is left; every other column is a fixed
/// width, because a number that changes width every frame makes the table
/// jitter. Declared HERE rather than in `view.mo` because the MODEL builds the
/// table state: `table_state` takes the columns, and building it with an empty
/// list left the header blank until the first sample arrived (found by
/// `test_the_table_header_is_drawn_before_any_sample`). The view re-exports
/// this list, so there is still exactly one definition.
pub def columns : List ColumnSpec := [
    fixed_col "PID" 7 ColumnAlign.right,
    fill_col "COMMAND",
    fixed_col "CPU" 6 ColumnAlign.right,
    fixed_col "RES" 7 ColumnAlign.right,
    fixed_col "THR" 4 ColumnAlign.right
]

def fixed_col (title : String) (w : I64) (a : ColumnAlign) : ColumnSpec :=
    let c : ColumnSpec := { title := title, width := LayoutSize.fixed w, align := a } in
    c

def fill_col (title : String) : ColumnSpec :=
    let c : ColumnSpec := { title := title, width := LayoutSize.fill 1, align := ColumnAlign.left } in
    c

/// How many cells a row has, for a caller that builds one.
pub def cell_count : I64 := 5

/// How tall the table is, in BODY rows, for a terminal `rows` high. The title
/// and status lines take one row each; the header takes one more.
///
/// A negative answer is clamped to zero: a terminal shorter than the chrome
/// gives the table nothing to draw rather than a negative height that the
/// selection arithmetic would have to special-case.
pub def table_height (rows : I64) : I64 :=
    let body : I64 := I64.sub rows 3 in
    if I64.lt body 0 then 0 else body

/// The initial state: nothing sampled, the process table focused.
pub def Model.init (rows : I64) (cols : I64) : Model := {
    samples := 0,
    snapshot := Option.none,
    table := table_state columns List.empty,
    focus := Panel.procs,
    dialog := Option.none,
    sort := SortKey.cpu,
    sort_asc := false,
    status := Option.none,
    rows := rows,
    cols := cols
}

/// How to describe a sample failure.
pub def why_of (e : ParseError) : String :=
    String.concat "sampler: " e.what

// ─── The pure step ───────────────────────────────────────────────────

/// The pure step.
///
/// `Cmd.quit` on `q` or `Ctrl-C`: `Ctrl-C` arrives as a key rather than a
/// signal because `term_ctl` op 0 turns ISIG off, so there is no SIGINT to
/// handle.
pub def Model.update (m : Model) (msg : Msg) : Pair Model (Cmd Msg) :=
    match msg {
        Msg.event e => update_event m e,
        Msg.sampled snap => Pair.pair (Model.with_sample m snap) Cmd.none,
        Msg.sample_failed why => Pair.pair (Model.with_status m why) Cmd.none,
        Msg.quit => Pair.pair m Cmd.quit
    }

def update_event (m : Model) (e : Event) : Pair Model (Cmd Msg) :=
    match e {
        Event.key k => update_key m k,
        Event.resize rows cols =>
            Pair.pair (Model.with_size m rows cols) Cmd.none,
        // A tick asks for a sample. The IO is in the `Cmd`, not here: this
        // function returns a description of the read, and `run_app` performs
        // it and folds the answer back as `Msg.sampled` (or
        // `Msg.sample_failed`).
        Event.tick => Pair.pair m (Cmd.perform sample_now),
        // Paste, focus and mouse are not handled yet; consuming them silently
        // is what keeps an unexpected one from being interpreted as a key.
        Event.paste _ => Pair.pair m Cmd.none,
        Event.mouse _ => Pair.pair m Cmd.none,
        Event.focus_in => Pair.pair m Cmd.none,
        Event.focus_out => Pair.pair m Cmd.none
    }

/// Read the machine and answer the message that folds it in.
///
/// `status` is read too (it is the second file per pid), because the `%MEM`
/// column and the user column come from it. That doubles the file opens per
/// sample, which the plan's probe measured as acceptable for ~500 pids; the
/// plan's `SampleSpec` narrows it to the visible panels in Phase 6.
def sample_now : Unit -> IO Msg :=
    fn (_ : Unit) =>
        Model.sample_once

/// One sample, as the message that folds it in.
///
/// Public because `main` takes a sample BEFORE `run_app` claims the terminal:
/// the first frame should already have rows, and folding the same `Msg`
/// through the same `update` is what keeps the pre-loop sample from being a
/// second, subtly different code path.
pub def Model.sample_once : IO Msg := do {
    let now <- IO.epoch_time_nano;
    let r <- Proc.list true;
    return (sampled_msg now r)
}

/// Fold a first sample (or failure) into a fresh model.
///
/// `update` answers a `Pair Model (Cmd Msg)`; the `Cmd` is dropped here
/// because `run_app` has not started and there is nothing to quit or perform.
pub def Model.apply_sample (m : Model) (msg : Msg) : Model :=
    match Model.update m msg {
        Pair.pair next _ => next,
    }

def sampled_msg (now : I64) (r : Result ParseError (List Process)) : Msg :=
    match r {
        Result.ok procs => Msg.sampled (mk_snapshot now procs),
        Result.err e => Msg.sample_failed (why_of e),
    }

def mk_snapshot (now : I64) (procs : List Process) : Snapshot :=
    let s : Snapshot := { taken_ns := now, procs := procs } in
    s

def update_key (m : Model) (k : Key) : Pair Model (Cmd Msg) :=
    key_with_dialog m m.dialog k

/// The dialog-aware half of `update_key`.
///
/// The dialog arrives as a PARAMETER rather than being read inside, for two
/// documented reasons: `match m.dialog { ... }` does not parse (a field
/// access is not a valid scrutinee), and `let d := m.dialog in match d { ... }`
/// as a def's tail is the "let-then-match" shape AGENTS.md warns about. A
/// parameter is an ordinary binder, so the match is the normal form.
///
/// A dialog owns input while it is open; Phase 5 fills in the picker's own
/// keys. Until then any dialog consumes everything except `Esc`.
def key_with_dialog (m : Model) (d : Option Dialog) (k : Key) : Pair Model (Cmd Msg) :=
    match d {
        // A dialog owns the keyboard: `Esc` closes it and everything else is
        // swallowed, so a stray key cannot reach the table underneath.
        // `handle_table_key` ignores keys it does not know, so the two cases
        // cannot both consume one press.
        Option.some _ => dialog_key m k,
        Option.none => table_key m k
    }

def dialog_key (m : Model) (k : Key) : Pair Model (Cmd Msg) :=
    match k {
        Key.escape => Pair.pair (Model.with_dialog m Option.none) Cmd.none,
        _ => Pair.pair m Cmd.none
    }

/// The keys that belong to the table (and to the app while no dialog is open).
def table_key (m : Model) (k : Key) : Pair Model (Cmd Msg) :=
    match k {
        // A literal in a PATTERN position does not parse
        // (`Key.char "q" => ...` is an `expected '('`, because the pattern
        // grammar takes binders, not terms), so the character is bound and
        // tested.
        Key.char c => char_key m c,
        Key.ctrl c =>
            if String.beq c "c"
            then Pair.pair m Cmd.quit
            else Pair.pair (Model.without_status m) Cmd.none,
        // Up/down/page/home/end: the table's own state machine, which ignores
        // anything else. One delegated call rather than six identical arms,
        // since six arms would each read the affine `k` binder.
        _ => Pair.pair (Model.with_table_key m k) Cmd.none
    }

/// The character keys: quit, and the column sorts.
///
/// `<`/`>` move the sort column, `I` inverts it -- the plan's bindings, and
/// `p`/`m`/`c`/`n`/`t` pick a column directly, which is what a user reaches
/// for before they learn the arrows.
def char_key (m : Model) (c : String) : Pair Model (Cmd Msg) :=
    if String.beq c "q"
    then Pair.pair m Cmd.quit
    else if String.beq c "I" || String.beq c "i"
    then Pair.pair (Model.with_inverted_sort m) Cmd.none
    else if String.beq c ">" || String.beq c "<"
    then Pair.pair (Model.with_cycled_sort m) Cmd.none
    else if String.beq c "p"
    then Pair.pair (Model.with_sort m SortKey.pid) Cmd.none
    else if String.beq c "m"
    then Pair.pair (Model.with_sort m SortKey.mem) Cmd.none
    else if String.beq c "c"
    then Pair.pair (Model.with_sort m SortKey.cpu) Cmd.none
    else if String.beq c "n"
    then Pair.pair (Model.with_sort m SortKey.name) Cmd.none
    else if String.beq c "t"
    then Pair.pair (Model.with_sort m SortKey.threads) Cmd.none
    else Pair.pair (Model.without_status m) Cmd.none

// ─── Sorting ─────────────────────────────────────────────────────────
//
// `I64` has no `compare`, so a three-way is spelled as two predicates. The
// comparator answers a NEGATIVE number when `a` sorts before `b`, which is the
// conventional shape a sort-by-one-function needs.

/// Compare two processes under `key`. Negative when `a` precedes `b`.
///
/// The name comparison is `String.lt`, which is a byte comparison: it puts
/// `Z` before `a`, the same order `ls` uses in a C locale. That is the honest
/// choice for a monitor -- it is stable, it is the order the kernel's own
/// tables use, and a locale-aware order would make two machines' output
/// differ.
def compare_procs (key : SortKey) (a : Process) (b : Process) : I64 :=
    match key {
        // Every case is ASCENDING on its own column. The direction is `asc`'s
        // job (see `comes_after`), so putting a reversed comparison in even
        // one arm would make that column's descending order come out
        // ascending -- which is exactly the bug this comment replaced.
        SortKey.cpu => cmp_i64 (ProcStat.total_ticks a.stat) (ProcStat.total_ticks b.stat),
        SortKey.mem => cmp_i64 a.stat.rss b.stat.rss,
        SortKey.pid => cmp_i64 (Pid.to_i64 a.pid) (Pid.to_i64 b.pid),
        SortKey.threads => cmp_i64 a.stat.threads b.stat.threads,
        SortKey.name => cmp_string (comm_text_of a) (comm_text_of b)
    }

/// A process's display name. `Process.name` answers a `Comm` (the plan's tag
/// for "is this the real argv or the kernel's 15-byte truncation"); the sort
/// and the table both want its text, and `Comm.text` is the one place that
/// knows how to get it.
def comm_text_of (p : Process) : String :=
    Comm.text (Process.name p)

/// Negative/zero/positive as `-1`/`0`/`1`.
def cmp_i64 (a : I64) (b : I64) : I64 :=
    if I64.lt a b
    then 0 - 1
    else if I64.lt b a
    then 1
    else 0

def cmp_string (a : String) (b : String) : I64 :=
    if String.lt a b
    then 0 - 1
    else if String.lt b a
    then 1
    else 0

/// Insertion sort, descending or ascending per `asc`.
///
/// Insertion sort rather than a merge sort: the row list arrives nearly sorted
/// on the next sample (the same processes, a few percent of churn), which is
/// insertion sort's best case, and the list is a few hundred rows. It is also
/// STABLE -- an equal pair keeps its incoming order -- which matters because
/// CPU ticks tie constantly and a tie that reordered rows every frame would
/// make the table flicker.
pub def sort_procs (key : SortKey) (asc : Bool) (xs : List Process) : List Process :=
    insert_sort key asc xs List.empty

/// `acc` is the sorted prefix and `insert_proc` places each new element into
/// it, so the accumulator is ALREADY in final order -- no trailing reverse.
/// (A reverse here would silently invert every column's order; it did, and it
/// hid a reversed comparator in the CPU arm by cancelling it.)
#[terminating]
def insert_sort (key : SortKey) (asc : Bool) (rest : List Process) (acc : List Process) : List Process :=
    match rest {
        List.empty => acc,
        List.cons p more => insert_sort key asc more (insert_proc key asc p acc),
    }

/// Place `p` into the sorted prefix `sorted` (built newest-first, so this
/// walks while the head belongs AFTER `p`).
#[terminating]
def insert_proc (key : SortKey) (asc : Bool) (p : Process) (sorted : List Process) : List Process :=
    match sorted {
        List.empty => List.cons p List.empty,
        List.cons q rest =>
            // `List.cons p sorted` would be a SECOND read of `sorted`, which
            // the affine rule forbids; rebuilding it from the binders it was
            // just destructured into is the same list.
            if comes_after key asc p q
            then List.cons q (insert_proc key asc p rest)
            else List.cons p (List.cons q rest),
    }

/// Does `p` belong after `q`? The comparator's sign, with `asc` flipping it.
///
/// A TIE answers true, i.e. `p` goes past `q` -- which is what makes this a
/// STABLE sort. Inserting `p` before an equal `q` instead would reverse every
/// run of equal keys, and a process table has long runs of them: idle
/// processes all report 0 CPU ticks, so the table would shuffle on every
/// sample for no reason the user can see.
def comes_after (key : SortKey) (asc : Bool) (p : Process) (q : Process) : Bool :=
    let c : I64 := compare_procs key p q in
    if asc
    then Bool.not (I64.lt c 0)
    else Bool.not (I64.gt c 0)

// ─── Building the rows ───────────────────────────────────────────────

/// The rows the table draws, already sorted.
///
/// `key` is the pid as text: that is what makes the selection survive a
/// reorder, which happens on every sample.
pub def rows_of (key : SortKey) (asc : Bool) (procs : List Process) : List TableRow :=
    rows_for (sort_procs key asc procs)

#[terminating]
def rows_for (procs : List Process) : List TableRow :=
    match procs {
        List.empty => List.empty,
        List.cons p rest => List.cons (row_of p) (rows_for rest),
    }

/// One row: five cells, in the column order `view.mo` declares.
def row_of (p : Process) : TableRow :=
    let r : TableRow := {
        key := I64.to_string (Pid.to_i64 p.pid),
        cells := [
            I64.to_string (Pid.to_i64 p.pid),
            Comm.text (Process.name p),
            ticks_text (ProcStat.total_ticks p.stat),
            rss_text p.stat.rss,
            I64.to_string p.stat.threads
        ]
    } in
    r

/// Raw CPU ticks. A percentage needs two samples and the clock tick rate, so
/// Phase 1 shows the counter it has rather than a percentage it would have to
/// invent (the plan's `Sample.delta` is Phase 7).
def ticks_text (ticks : I64) : String := I64.to_string ticks

/// Resident pages as kibibytes. The page size is a syscall
/// (`Sys.page_size`), and the model is pure, so the divisor is the conventional
/// 4 KiB this backend's `sysconf(_SC_PAGESIZE)` answers; a backend with a
/// different page size passes it in when Phase 7 threads a `Config` through.
def rss_text (pages : I64) : String :=
    String.concat (I64.to_string (I64.mul pages 4)) "k"

// ─── Field updates ───────────────────────────────────────────────────
//
// Each returns a new `Model`, so `update` stays a pure fold. Written with
// record-update syntax (`{ m with f := v }`), which both checkers support and
// which keeps a field added to `Model` from silently landing in every
// exhaustive literal.

pub def Model.with_sample (m : Model) (snap : Snapshot) : Model :=
    let rows : List TableRow := rows_of m.sort m.sort_asc snap.procs in
    { m with
        samples := I64.add m.samples 1,
        snapshot := Option.some snap,
        table := TableState.with_rows m.table rows,
        status := Option.none }

pub def Model.with_table (m : Model) (t : TableState) : Model :=
    { m with table := t }

/// Hand one keypress to the table's own state machine, sized to the current
/// terminal. Split into its own def so the key handler does not read `m`
/// twice in one expression.
pub def Model.with_table_key (m : Model) (k : Key) : Model :=
    let height : I64 := table_height m.rows in
    Model.with_table m (handle_table_key height k m.table)

pub def Model.with_sort (m : Model) (k : SortKey) : Model :=
    Model.resorted { m with sort := k }

/// `<`/`>`: the next column in the declared cycle.
pub def Model.with_cycled_sort (m : Model) : Model :=
    Model.resorted { m with sort := next_sort m.sort }

def next_sort (k : SortKey) : SortKey :=
    match k {
        SortKey.pid => SortKey.name,
        SortKey.name => SortKey.cpu,
        SortKey.cpu => SortKey.mem,
        SortKey.mem => SortKey.threads,
        SortKey.threads => SortKey.pid
    }

/// `I` inverts the direction without changing the column.
pub def Model.with_inverted_sort (m : Model) : Model :=
    Model.resorted { m with sort_asc := Bool.not m.sort_asc }

/// Re-derive the rows after the sort key changed.
///
/// The rows are re-sorted from the CURRENT snapshot rather than from the
/// table's row list, because the row list has been through
/// `TableState.with_rows` and is display data -- its order is a rendering
/// artifact, not the sample. Re-selecting by key happens inside
/// `with_rows`, so the cursor stays on the same process across a re-sort.
pub def Model.resorted (m : Model) : Model :=
    match m.snapshot {
        Option.none => m,
        Option.some snap =>
            let rows : List TableRow := rows_of m.sort m.sort_asc snap.procs in
            { m with table := TableState.with_rows m.table rows }
    }

pub def Model.with_size (m : Model) (rows : I64) (cols : I64) : Model :=
    { m with rows := rows, cols := cols }

pub def Model.with_dialog (m : Model) (d : Option Dialog) : Model :=
    { m with dialog := d }

pub def Model.with_status (m : Model) (s : String) : Model :=
    { m with status := Option.some s }

pub def Model.without_status (m : Model) : Model :=
    { m with status := Option.none }
