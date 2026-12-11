/// Tests for the status bar (`src/widgets/statusbar.mo`).
///
/// Pure text assembly: the widget half is a `row` of labels and a spacer, so
/// what is worth pinning is the text it asks the renderer to draw.

use tui::widgets::statusbar {
    Hint, StatusBar, status_bar, status_bar_idle, Hint.text,
    StatusBar.hints_text, StatusBar.status_text, StatusBar.with_status, StatusBar.clear,
}

def hint (key : String) (what : String) : Hint :=
    let h : Hint := { key := key, what := what } in
    h

def two : List Hint := [hint "q" "quit", hint "k" "kill"]

#[test]
def test_hint_text_is_key_colon_what : Bool :=
    String.beq (Hint.text (hint "q" "quit")) "q:quit"

/// Hints are separated by TWO spaces: one reads as a run-on word at 80
/// columns, which is the width a monitor usually runs at.
#[test]
def test_hints_join_with_two_spaces : Bool :=
    let b : StatusBar := status_bar_idle two in
    String.beq (StatusBar.hints_text b) "q:quit  k:kill"

#[test]
def test_no_hints_is_empty : Bool :=
    let b : StatusBar := status_bar_idle List.empty in
    String.beq (StatusBar.hints_text b) ""

/// Idle is an EMPTY left half, not a placeholder: "nothing to say" and "say
/// the empty string" are different states, which is why `status` is an
/// `Option`.
#[test]
def test_idle_status_is_empty_text : Bool :=
    let b : StatusBar := status_bar_idle two in
    String.beq (StatusBar.status_text b) ""

#[test]
def test_status_replaces_the_left_half : Bool :=
    let b : StatusBar := status_bar (Option.some "3 processes signalled") two in
    String.beq (StatusBar.status_text b) "3 processes signalled"

/// Any keypress clears a status, so a stale message does not outlive the key
/// that produced it. The hints survive.
#[test]
def test_clear_drops_the_status_but_keeps_hints : Bool :=
    let b0 : StatusBar := status_bar (Option.some "sent") two in
    let b : StatusBar := StatusBar.clear b0 in
    Bool.and (String.beq (StatusBar.status_text b) "")
        (String.beq (StatusBar.hints_text b) "q:quit  k:kill")

#[test]
def test_with_status_replaces_it : Bool :=
    let b0 : StatusBar := status_bar_idle two in
    let b : StatusBar := StatusBar.with_status b0 (Option.some "ok") in
    String.beq (StatusBar.status_text b) "ok"
