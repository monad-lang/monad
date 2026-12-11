// Pasting, and the UTF-8 character edits a paste made urgent.
//
// TWO REGRESSIONS ARE PINNED HERE, and neither is a feature request:
//
//   1. A PASTE USED TO DO NOTHING. `tui` has decoded bracketed paste into
//      `Event.paste` since the paste work landed, and ply's `on_event` folded
//      every event but keys and the mouse into `EditorMsg.tick` -- so the
//      terminal reported a paste and the editor dropped it. The first group
//      below drives a REAL `Event.paste` through `on_event` and `update`, so a
//      future catch-all cannot silently swallow it again.
//
//   2. A MULTI-BYTE CHARACTER COULD NOT BE DELETED. Insert-mode Backspace and
//      `h`/`l` moved one BYTE, so after `é` a Backspace landed mid-character
//      and `Transaction.validate` rejected it (`splits_char`) -- the caret
//      stayed put and the status line said so. The second group pins the
//      character-wise rule, and it is what makes a pasted multi-byte block
//      safe to edit afterwards.
//
// THE EXPECTATIONS ARE DERIVED BY HAND from each command's rule, never by
// re-running the command (this mote's discipline, `commands_tests.mo`'s
// header): every byte offset below is written out beside the text it names.
//
// NO RECORD PATTERNS OR BARE STRUCT LITERALS IN `#[test]` DEFS -- the two-host
// inference hazard. Every answer goes through an accessor.

use lib::types {Mode, Rope, Selection, Selections}
use lib::model {Document, Document.of_text, EditorState, EditorState.init,
    EditorState.mode_of, EditorState.with_mode, EditorState.with_selections,
    EditorState.status_of, EditorState.active_doc, EditorState.selections_of,
    EditorState.registers_of, EditorState.cmd_line_of, EditorMsg, on_event}
use lib::rope {Rope.to_string}
use lib::selection {Selections.at_ranges, Selections.primary_sel, Selection.cursor}
use lib::commands {update, cmd_paste_text, browser_drop_last}
use tui::types {Key, Event}
use std::list {}
use init::shared {Shared}
use lib::instances {}

// ── Builders ──────────────────────────────────────────────────────────────

/// An editor over `text`, 24 rows by 80 columns.
def pt_state (text : String) : EditorState :=
    EditorState.init (Document.of_text text) 24 80

/// The active buffer's text, or `<none>`.
def pt_text (st : EditorState) : String :=
    match EditorState.active_doc st {
        Option.some doc => Rope.to_string (pt_doc_rope doc),
        Option.none => "<none>"
    }

def pt_doc_rope (doc : Document) : Rope :=
    match doc { { rope, .. } => rope }

/// One `update` step over a message, keeping the state.
def pt_fold (st : EditorState) (msg : EditorMsg) : EditorState :=
    match update st msg {
        Pair.pair after _ => after
    }

/// A pasted block, folded through exactly the path the loop uses: the raw
/// `Event`, `on_event`, then `update`.
def pt_paste (st : EditorState) (text : String) : EditorState :=
    pt_fold st (on_event (Event.paste text))

/// A character key.
def pt_key (c : String) : Key := Key.char c

/// One key press, keeping the state.
def pt_press (st : EditorState) (k : Key) : EditorState :=
    let msg : EditorMsg := EditorMsg.key k in
    pt_fold st msg

/// A keystroke script, folded through `update`.
#[terminating]
def pt_keys (st : EditorState) (ks : List Key) : EditorState :=
    match ks {
        List.empty => st,
        List.cons k rest => pt_keys (pt_press st k) rest
    }

/// The primary head, or -1 when there is none.
def pt_head (st : EditorState) : I64 :=
    match Selections.primary_sel (EditorState.selections_of st) {
        Option.some s => Selection.cursor s,
        Option.none => 0 - 1
    }

/// Whether the state is in `Mode.normal`.
def pt_is_normal (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.normal => true,
        _ => false
    }

/// The newest register, or `<empty>`.
def pt_newest_register (st : EditorState) : String :=
    match EditorState.registers_of st {
        List.empty => "<empty>",
        List.cons newest _rest => newest
    }

/// A bare cursor at `off`.
def pt_cursor (off : I64) : Selection := { anchor := off, head := off }

/// `st` with two cursors, at `first` and `second`, on the focused view.
///
/// A TWO-CARET STATE CANNOT BE BUILT FROM KEYSTROKES here, and the door is
/// `EditorState.with_selections` -- the very one a paste writes its rebuilt
/// carets through.
def pt_two_heads (st : EditorState) (first : I64) (second : I64) : EditorState :=
    let rs : List Selection := [pt_cursor first, pt_cursor second] in
    let sel : Selections := Selections.at_ranges rs in
    EditorState.with_selections st sel

// ── 1. the wiring: a paste reaches the buffer at all ──────────────────────

/// THE REGRESSION: a real `Event.paste` inserts its text.
///
/// Before the `on_event` arm, this event became `EditorMsg.tick` and the
/// buffer stayed empty -- this assertion failed on `""` vs `"XYab"`.
#[test]
def test_paste_event_inserts_at_the_caret : Bool :=
    String.beq (pt_text (pt_paste (pt_state "ab") "XY")) "XYab"

/// The caret ends AFTER the pasted text (`insert_at`'s rule: the head does not
/// jump back over what was just inserted), so a second paste appends rather
/// than reversing the two.
#[test]
def test_paste_leaves_the_caret_after_the_text : Bool :=
    I64.beq (pt_head (pt_paste (pt_state "ab") "XY")) 2

/// Two pastes read in the order they were pasted.
#[test]
def test_two_pastes_append : Bool :=
    let once : EditorState := pt_paste (pt_state "ab") "X" in
    String.beq (pt_text (pt_paste once "Y")) "XYab"

/// A PASTE DOES NOT CHANGE THE MODE: pasting in normal mode stays in normal
/// mode (a paste is an edit, not an `i`).
#[test]
def test_paste_does_not_enter_insert_mode : Bool :=
    pt_is_normal (pt_paste (pt_state "ab") "X")

/// A paste is ONE revision, so one `u` takes the whole block back out -- the
/// property that makes pasting a block feel like one edit.
#[test]
def test_paste_is_one_undo_step : Bool :=
    let after : EditorState :=
        pt_keys (pt_paste (pt_state "ab") "XYZ") [pt_key "u"] in
    String.beq (pt_text after) "ab"

/// The pasted block becomes the newest register, so `p` repeats it. Fixture
/// "ab": the paste puts `XY` at 0 and the caret at 2, so `p` inserts at 2.
#[test]
def test_paste_is_repeatable_with_p : Bool :=
    let after : EditorState :=
        pt_keys (pt_paste (pt_state "ab") "XY") [pt_key "p"] in
    String.beq (pt_text after) "XYXYab"

/// The register holds the pasted text itself.
#[test]
def test_paste_fills_the_newest_register : Bool :=
    String.beq (pt_newest_register (pt_paste (pt_state "ab") "XY")) "XY"

// ── 2. multi-byte text, the reason paste and UTF-8 ship together ──────────

/// A pasted multi-byte block round-trips byte for byte: `é` is 2 bytes, `—` 3,
/// `🧵` 4 -- 9 in all, which is where the caret lands.
#[test]
def test_paste_multibyte_round_trips : Bool :=
    let after : EditorState := pt_paste (pt_state "") "é—🧵" in
    String.beq (pt_text after) "é—🧵" && I64.beq (pt_head after) 9

/// TYPING A MULTI-BYTE CHARACTER THEN BACKSPACING REMOVES THE WHOLE CHARACTER.
///
/// The second regression, and the assertion is the BUFFER: the old byte-wise
/// Backspace had its change REJECTED and left the `é` in place, so this
/// expected `""` failed on `"é"`. `i` enters insert mode at 0, `é` inserts two
/// bytes, Backspace deletes both.
#[test]
def test_backspace_deletes_a_whole_character : Bool :=
    let after : EditorState :=
        pt_keys (pt_state "") [pt_key "i", pt_key "é", Key.backspace, Key.escape] in
    String.beq (pt_text after) ""

/// The same with ASCII after it: typing `a`, `é`, `b` (4 bytes, head at 4) then
/// two Backspaces leaves `a` with the caret at 1.
#[test]
def test_backspace_crosses_multibyte_then_ascii : Bool :=
    let after : EditorState :=
        pt_keys (pt_state "") [pt_key "i", pt_key "a", pt_key "é", pt_key "b",
            Key.backspace, Key.backspace] in
    String.beq (pt_text after) "a" && I64.beq (pt_head after) 1

/// NO REJECTION IS REPORTED, which is the symptom the bug had: the old
/// Backspace answered `"edit rejected: offset splits a character"` in the
/// status line instead of editing.
#[test]
def test_backspace_multibyte_reports_nothing : Bool :=
    let after : EditorState :=
        pt_keys (pt_state "") [pt_key "i", pt_key "é", Key.backspace] in
    String.beq (EditorState.status_of after) ""

/// `l` steps over a WHOLE character: in `aéb` (`a` 1 byte, `é` 2, `b` 1),
/// `l` twice from 0 is byte 3, not byte 2 which sits inside the `é`.
#[test]
def test_move_right_is_character_wise : Bool :=
    I64.beq (pt_head (pt_keys (pt_state "aéb") [pt_key "l", pt_key "l"])) 3

/// `h` mirrors it: from byte 3, one `h` is byte 1, where the `é` starts.
#[test]
def test_move_left_is_character_wise : Bool :=
    I64.beq (pt_head (pt_keys (pt_state "aéb") [pt_key "l", pt_key "l", pt_key "h"])) 1

/// `h` at the buffer's start stays at 0 rather than walking off the front.
#[test]
def test_move_left_at_start_is_zero : Bool :=
    I64.beq (pt_head (pt_keys (pt_state "aéb") [pt_key "h"])) 0

/// `h` crosses a newline as ONE byte, the rule `line_drop_point` states for the
/// one-line modes. Fixture "xa\né": `x` 0, `a` 1, `\n` 2, `é` 3-4. From the
/// pasted caret at 1, three `l`s reach 5 (the end) and one `h` lands at 3.
#[test]
def test_move_left_crosses_a_newline : Bool :=
    let start : EditorState := pt_paste (pt_state "a\né") "x" in
    let moved : EditorState :=
        pt_keys start [pt_key "l", pt_key "l", pt_key "l", pt_key "h"] in
    I64.beq (pt_head moved) 3

/// A pasted multi-byte block can be selected whole and deleted, the pairing
/// that makes a paste usable: `%` selects everything, `d` deletes it.
#[test]
def test_pasted_multibyte_block_deletes_whole : Bool :=
    let after : EditorState :=
        pt_keys (pt_paste (pt_state "") "héllo") [pt_key "%", pt_key "d"] in
    String.beq (pt_text after) ""

// ── 3. newline and control-byte normalisation ─────────────────────────────

/// CRLF becomes LF, so a paste from a CRLF clipboard does not put a stray `\r`
/// at the end of every line.
#[test]
def test_paste_normalises_crlf : Bool :=
    String.beq (pt_text (pt_paste (pt_state "") "a\r\nb")) "a\nb"

/// A lone CR goes too: it is a line ending whose other half never arrived.
#[test]
def test_paste_drops_a_lone_cr : Bool :=
    String.beq (pt_text (pt_paste (pt_state "") "a\rb")) "ab"

/// Tab survives -- it is legitimate text and the renderer has a rule for it.
#[test]
def test_paste_keeps_tabs : Bool :=
    String.beq (pt_text (pt_paste (pt_state "") "a\tb")) "a\tb"

/// Other control bytes are dropped: an ANSI colour sequence in a clipboard must
/// not put bytes in the buffer that the renderer paints as spaces.
#[test]
def test_paste_drops_control_bytes : Bool :=
    String.beq (pt_text (pt_paste (pt_state "") "a\u{1b}[0mb")) "a[0mb"

/// A NEWLINE IS KEPT, not treated as a control byte: a three-line paste is
/// three lines.
#[test]
def test_paste_keeps_newlines : Bool :=
    String.beq (pt_text (pt_paste (pt_state "") "a\nb\nc")) "a\nb\nc"

/// A newline pasted while typing is TEXT, not an Enter key: it must not leave
/// insert mode, and it must not run anything.
#[test]
def test_pasted_newline_is_text_not_enter : Bool :=
    let after : EditorState :=
        pt_paste (pt_keys (pt_state "ab") [pt_key "i"]) "x\ny" in
    String.beq (pt_text after) "x\nyab"

// ── 4. the one-line modes and the read-only boxes ─────────────────────────

/// A paste on the `:` line appends ITS FIRST LINE: the payload is one row, and
/// a newline in it would leave a command `run_command_line` cannot parse.
#[test]
def test_paste_on_the_command_line_takes_the_first_line : Bool :=
    let opened : EditorState := pt_press (pt_state "x") (pt_key ":") in
    String.beq (EditorState.cmd_line_of (pt_paste opened "wq\nrest")) "wq"

/// The `/` line's payload is its pasted first line, and the buffer is
/// untouched by it.
#[test]
def test_paste_on_the_search_line_takes_the_first_line : Bool :=
    let opened : EditorState := pt_press (pt_state "x") (pt_key "/") in
    let after : EditorState := pt_paste opened "foo\nbar" in
    match EditorState.mode_of after {
        Mode.search query => String.beq query "foo" && String.beq (pt_text after) "x",
        _ => false
    }

/// A paste is IGNORED in a read-only box: the hover box's payload is an answer,
/// not a text field, so the buffer cannot change under it.
#[test]
def test_paste_is_ignored_in_hover : Bool :=
    let hovering : EditorState :=
        EditorState.with_mode (pt_state "x") (Mode.hover "answer" 0) in
    let after : EditorState := pt_paste hovering "zz" in
    String.beq (pt_text after) "x" && pt_still_hovering after

/// Still in the hover box, and its payload untouched.
def pt_still_hovering (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.hover text _scroll => String.beq text "answer",
        _ => false
    }

/// A paste in insert mode is inserted, and insert mode is where it stays -- a
/// paste never changes the mode.
#[test]
def test_paste_keeps_insert_mode : Bool :=
    let after : EditorState := pt_paste (pt_keys (pt_state "ab") [pt_key "i"]) "XY" in
    match EditorState.mode_of after {
        Mode.insert => String.beq (pt_text after) "XYab",
        _ => false
    }

// ── 5. the browser filter survives a multi-byte Backspace ─────────────────

/// `browser_drop_last` drops a whole CHARACTER, so a pasted multi-byte filter
/// stays valid UTF-8 after a Backspace. `héllo` minus `o`, `l`, `l`, `é` is
/// `h`; a byte-wise drop would have left the first byte of the `é` behind.
#[test]
def test_browser_filter_drops_a_whole_character : Bool :=
    let one : String := browser_drop_last "héllo" in
    let two : String := browser_drop_last one in
    let three : String := browser_drop_last two in
    String.beq (browser_drop_last three) "h"

/// An empty filter is left alone rather than indexed backwards.
#[test]
def test_browser_filter_drop_empty : Bool :=
    String.beq (browser_drop_last "") ""

// ── 6. two heads at once (a paste is per-selection) ──────────────────────

/// THE PASTE LANDS AT EVERY HEAD IN ONE TRANSACTION. Fixture "abcdef" with
/// heads at 0 and 3 and a pasted `XY` is "XYabcXYdef".
#[test]
def test_paste_lands_at_every_head : Bool :=
    let start : EditorState := pt_two_heads (pt_state "abcdef") 0 3 in
    let after : EditorState :=
        match cmd_paste_text start "XY" {
            Pair.pair next _ => next
        } in
    String.beq (pt_text after) "XYabcXYdef"

/// THE LATER CARET MOVE ACCUMULATES. The primary caret is the last head, moved
/// past its own text AND past the insertion before it: 3 + 2 + 2 = 7. The
/// naive `head + len` would have left it at 5, inside the `c`.
#[test]
def test_two_head_paste_primary_caret : Bool :=
    let start : EditorState := pt_two_heads (pt_state "abcdef") 0 3 in
    let after : EditorState :=
        match cmd_paste_text start "XY" {
            Pair.pair next _ => next
        } in
    I64.beq (pt_head after) 7

/// A two-head paste is still ONE revision: one `u` removes both insertions.
#[test]
def test_two_head_paste_is_one_undo_step : Bool :=
    let start : EditorState := pt_two_heads (pt_state "abcdef") 0 3 in
    let pasted : EditorState :=
        match cmd_paste_text start "XY" {
            Pair.pair next _ => next
        } in
    String.beq (pt_text (pt_keys pasted [pt_key "u"])) "abcdef"
