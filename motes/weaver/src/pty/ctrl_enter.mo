// weaver / pty / ctrl_enter -- Ctrl+Enter inserts a newline instead of
// submitting, and the terminal gets its keyboard mode back on exit.
//
// The wire half is pinned without a terminal (`tui/src/tests/
// decode_tests.mo`): the app pushes the kitty keyboard protocol's
// disambiguate flag and decodes `CSI 13;5 u` as `Key.ctrl "\r"`. What
// only a live run can show is that the two halves are actually WIRED --
// that the flag is sent before the first frame, that a `CSI 13;5 u`
// report lands as a newline in the input box, that Enter still submits,
// and that the mode is popped on the way out.
use pty::spawn {Pty, Output}
use pty::check {Check.report}
use weaver::pty_support {
    run_gated, with_root, fixture_path, spawn, pos_row, any_row, quit_cleanly
}
use std::io {IO.println}

/// The protocol push, as `Terminal.enable_keyboard_enhancement_code`
/// spells it. Asserted literally: this is a wire contract with the
/// terminal, not an internal choice.
pub def enable_code : String := "\u{1b}[>1u"

/// The pop.
pub def disable_code : String := "\u{1b}[<u"

/// Ctrl+Enter's report, and plain Enter's, as a terminal with the flag on
/// sends them.
def ctrl_enter : String := "\u{1b}[13;5u"
def plain_enter : String := "\u{1b}[13u"

/// Shift+Enter's report (`13;2`): the PREFERRED binding, because it is the
/// one terminals deliver most reliably once the protocol is on.
def shift_enter : String := "\u{1b}[13;2u"

def saw_alt (o : Output) : Bool := Output.contains o "\u{1b}[?1049h"

def tight_has (o : Output) (needle : String) : Bool :=
    String.contains (Output.tight o) needle

/// The first frame: the placeholder is painted, so the setup writes have
/// been flushed and the input box exists to type into.
def first_frame (o : Output) : Bool :=
    Bool.and (saw_alt o) (tight_has o "typeamessage")

def row_has (o : Output) (r : I64) (needle : String) : Bool :=
    String.contains (Output.row_text o r) needle

/// The input box's rows: the placeholder's row and the one above it (the
/// box grows UPWARD as lines are added, so the older line moves up).
def two_lines_shown (o : Output) (first : String) (second : String) : Bool :=
    match Output.find o second {
        Option.none => false,
        Option.some p => row_has o (pos_row p) second
            && row_has o (pos_row p - 1) first
    }

def ctrl_enter_go (m : Pty) : IO Bool := do {
    let up <- Pty.wait_until m first_frame 6000;
    let o0 <- Pty.output m;
    let a <- Check.report "the keyboard protocol is pushed before the first frame"
        (Output.contains o0 enable_code);
    // Type a line, then Ctrl+Enter, then a second line: if the first
    // report had SUBMITTED, the box would be empty and "first" would be
    // in the transcript instead of in the box above "second".
    Pty.send_text m "first";
    let typed <- Pty.wait_until m (fn (o : Output) => tight_has o "first") 3000;
    let b <- Check.report "the first line is in the input box" typed;
    Pty.send_text m ctrl_enter;
    Pty.pump m 300;
    Pty.send_text m "second";
    let both <- Pty.wait_until m (fn (o : Output) => two_lines_shown o "first" "second") 3000;
    let c <- Check.report "Ctrl+Enter starts a second line in the box" both;
    // Plain Enter still submits: both lines land in the transcript, on
    // separate echoed rows.
    Pty.send_text m plain_enter;
    let submitted <- Pty.wait_until m (fn (o : Output) =>
        any_row o.grid "first" 1 16 && any_row o.grid "second" 1 16) 8000;
    let e <- Check.report "Enter submits the whole multiline value" submitted;
    let left <- quit_cleanly m 6000;
    let f <- Check.report "double Ctrl+C exits cleanly" left;
    let o2 <- Pty.output m;
    let g <- Check.report "the keyboard protocol is popped on exit"
        (Output.contains o2 disable_code);
    // Both were sent, and the pop exists -- the app pushed and popped its
    // own flag rather than turning the protocol off under a shell that
    // configured it.
    let h <- Check.report "the push and the pop are both on the wire"
        (Bool.and (Output.contains o2 enable_code) (Output.contains o2 disable_code));
    Pty.finish m;
    return (Bool.and up (Bool.and a (Bool.and b (Bool.and c (Bool.and e (Bool.and f (Bool.and g h)))))))
}

/// Shift+Enter behaves exactly like Ctrl+Enter: a newline in the box, and
/// Enter still submits. Separate from the Ctrl+Enter driver because they
/// are separate WIRE reports -- a decoder that handles one and not the
/// other is the bug this catches.
def shift_enter_go (m : Pty) : IO Bool := do {
    let up <- Pty.wait_until m first_frame 6000;
    let a <- Check.report "shift_enter: the keyboard protocol is pushed" up;
    Pty.send_text m "alpha";
    let typed <- Pty.wait_until m (fn (o : Output) => tight_has o "alpha") 3000;
    let b <- Check.report "shift_enter: the first line is in the input box" typed;
    Pty.send_text m shift_enter;
    Pty.pump m 300;
    Pty.send_text m "beta";
    let both <- Pty.wait_until m (fn (o : Output) => two_lines_shown o "alpha" "beta") 3000;
    let c <- Check.report "Shift+Enter starts a second line in the box" both;
    Pty.send_text m plain_enter;
    let submitted <- Pty.wait_until m (fn (o : Output) =>
        any_row o.grid "alpha" 1 16 && any_row o.grid "beta" 1 16) 8000;
    let e <- Check.report "shift_enter: Enter submits the whole multiline value" submitted;
    let left <- quit_cleanly m 6000;
    let f <- Check.report "shift_enter: double Ctrl+C exits cleanly" left;
    Pty.finish m;
    return (Bool.and a (Bool.and b (Bool.and c (Bool.and e f))))
}

def shift_enter_run (bin : String) (root : String) : IO Bool := do {
    let turns <- fixture_path "turns_select.json";
    let r <- spawn bin "mock" 24 80 root (Option.some turns) List.empty;
    match r {
        Result.err e => do { IO.println (String.concat "FAIL pty shift_enter spawn: " e); return false },
        Result.ok m => shift_enter_go m
    }
}

pub def run_shift_enter_newline : IO Bool :=
    run_gated "pty weaver shift_enter" test_shift_enter_body

def test_shift_enter_body (bin : String) : IO Bool :=
    with_root "shift_enter" (fn (root : String) => shift_enter_run bin root)

def ctrl_enter_run (bin : String) (root : String) : IO Bool := do {
    let turns <- fixture_path "turns_select.json";
    let r <- spawn bin "mock" 24 80 root (Option.some turns) List.empty;
    match r {
        Result.err e => do { IO.println (String.concat "FAIL pty ctrl_enter spawn: " e); return false },
        Result.ok m => ctrl_enter_go m
    }
}

pub def run_ctrl_enter_newline : IO Bool :=
    run_gated "pty weaver ctrl_enter" test_ctrl_enter_body

def test_ctrl_enter_body (bin : String) : IO Bool :=
    with_root "ctrl_enter" (fn (root : String) => ctrl_enter_run bin root)
