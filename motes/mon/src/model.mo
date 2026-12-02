/// `mon`'s state and its pure step function.
///
/// The whole point of this module is that `update` performs NO IO: every
/// effect comes back as a `Cmd` and is run by `run_app`
/// (`motes/tui/src/tui.mo`). That is what makes the behaviour testable by
/// folding a list of `Msg`s, with no terminal and no /proc
/// (`src/tests/update_tests.mo`).
///
/// Phase 0 has no sampler yet -- `motes/system`, which owns the /proc
/// parsers, does not exist. So `Msg.sampled` carries a `Snapshot` whose
/// fields are still empty, and the tick increments a counter so the loop is
/// visibly alive. The `Msg`/`Cmd` shapes are already the ones Phase 1
/// needs, so filling them in is a body change, not a redesign.

use tui::tui {Cmd}
use tui::types {Event, Key}

/// Which panel has focus. Only `procs` is reachable in Phase 0, but the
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

/// The state `run_app` folds messages into.
///
/// A plain `struct`, not a parameterized one: parameterized structs do not
/// parse on the current nightly, which is the same note `tui.mo`'s `App`
/// carries.
pub struct Model {
    /// How many ticks have been folded. Phase 0's only evidence that the
    /// loop is running; Phase 1 replaces it with the sample count.
    ticks : I64,
    /// The most recent sample, if any. `none` draws the "waiting" view.
    snapshot : Option Snapshot,
    focus : Panel,
    zoomed : Bool,
    dialog : Option Dialog,
    /// The last error or confirmation, cleared on the next key. One line:
    /// a status bar is one row, so a list would scroll the terminal.
    status : Option String,
    rows : I64,
    cols : I64
}

/// One reading of the machine.
///
/// Empty in Phase 0 on purpose: the fields arrive with `motes/system`'s
/// parsers, and inventing placeholders here would mean a view that draws
/// zeroes as if they were measurements.
pub struct Snapshot {
    /// Monotonic reading time in nanoseconds -- `Sample.delta` needs two
    /// of these to turn counters into rates.
    taken_ns : I64
}

/// `Model` is an immutable VALUE: duplicating it aliases the same structure,
/// so `Copy` is the honest instance. This is the rule the affine checker is
/// asking for -- without it a record update (`{ m with ticks := ... }`) is
/// two uses of one binder, and the plan's `update` could not be a plain
/// pure function at all.
///
/// Every field is itself `Copy` (`String` is an immutable pointer,
/// `Option`/`I64`/`Bool` are values), so nothing here can be mutated through
/// a duplicate. Same reasoning and same spelling as `llvm/src/ir.mo`'s
/// `instance Copy LLVMValue` on its immutable IR nodes.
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
    /// A sample completed (Phase 1: produced by `Cmd.perform`).
    sampled (snap : Snapshot),
    /// The user asked to quit.
    quit
}

/// The initial state: nothing sampled, the process table focused.
pub def Model.init (rows : I64) (cols : I64) : Model := {
    ticks := 0,
    snapshot := Option.none,
    focus := Panel.procs,
    zoomed := false,
    dialog := Option.none,
    status := Option.none,
    rows := rows,
    cols := cols
}

/// The pure step.
///
/// `Cmd.quit` on `q` or `Ctrl-C`: `Ctrl-C` arrives as a key rather than a
/// signal because `term_ctl` op 0 turns ISIG off, so there is no SIGINT to
/// handle.
pub def Model.update (m : Model) (msg : Msg) : Pair Model (Cmd Msg) :=
    match msg {
        Msg.event e => update_event m e,
        Msg.sampled snap => Pair.pair (Model.with_snapshot m snap) Cmd.none,
        Msg.quit => Pair.pair m Cmd.quit
    }

def update_event (m : Model) (e : Event) : Pair Model (Cmd Msg) :=
    match e {
        Event.key k => update_key m k,
        Event.resize rows cols =>
            Pair.pair (Model.with_size m rows cols) Cmd.none,
        // A tick asks for a sample. Phase 0 has nothing to sample, so it
        // only counts: the counter is what proves the loop is ticking, and
        // a test asserts on it.
        Event.tick =>
            Pair.pair (Model.with_tick m) Cmd.none,
        // Paste, focus and mouse are not handled in Phase 0; consuming them
        // silently is what keeps an unexpected one from being interpreted as
        // a key.
        Event.paste _ => Pair.pair m Cmd.none,
        Event.mouse _ => Pair.pair m Cmd.none,
        Event.focus_in => Pair.pair m Cmd.none,
        Event.focus_out => Pair.pair m Cmd.none
    }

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
        Option.some _ =>
            match k {
                Key.escape => Pair.pair (Model.with_dialog m Option.none) Cmd.none,
                _ => Pair.pair m Cmd.none
            },
        Option.none =>
            match k {
                // A literal in a PATTERN position does not parse
                // (`Key.char "q" => ...` is an `expected '('`, because the
                // pattern grammar takes binders, not terms), so the
                // character is bound and tested. Same rule in view.mo.
                Key.char c =>
                    if String.beq c "q"
                    then Pair.pair m Cmd.quit
                    else Pair.pair (Model.without_status m) Cmd.none,
                Key.ctrl c =>
                    if String.beq c "c"
                    then Pair.pair m Cmd.quit
                    else Pair.pair (Model.without_status m) Cmd.none,
                // Any other key clears the status line, so a stale error
                // does not outlive the keypress it reacted to.
                _ => Pair.pair (Model.without_status m) Cmd.none
            }
    }

// ─── field updates ───────────────────────────────────────────────────
//
// Each returns a new `Model`, so `update` stays a pure fold. Written with
// record-update syntax (`{ m with f := v }`), which both checkers support
// and which keeps a field added to `Model` from silently landing in seven
// exhaustive literals.

pub def Model.with_tick (m : Model) : Model :=
    { m with ticks := I64.add m.ticks 1 }

pub def Model.with_snapshot (m : Model) (snap : Snapshot) : Model :=
    { m with snapshot := Option.some snap }

pub def Model.with_size (m : Model) (rows : I64) (cols : I64) : Model :=
    { m with rows := rows, cols := cols }

pub def Model.with_dialog (m : Model) (d : Option Dialog) : Model :=
    { m with dialog := d }

pub def Model.with_status (m : Model) (s : String) : Model :=
    { m with status := Option.some s }

pub def Model.without_status (m : Model) : Model :=
    { m with status := Option.none }
