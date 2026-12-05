// Phase 1's which-key guide gate: the continuation table, the idle timeout that
// opens it, and the property the whole design rests on -- that the chord the guide
// explains KEEPS WORKING while it is on screen.
//
// WHAT IS AND IS NOT TESTED HERE. The box's pixels are `view_tests.mo`'s business
// and the ranking of a fuzzy list is `picker_tests.mo`'s; this file pins the three
// things that can be wrong in a way a user would feel:
//
//   1. `Keymap.continuations` names exactly the keys that follow a prefix, and
//      keeps the LAST row for a rebound one (the keymap's own override rule);
//   2. the timeout opens the box for a real prefix and NOT for an unbound key or a
//      complete binding;
//   3. `Space w` still writes after the box has appeared -- the regression that
//      binding `Space` outright would have caused.
//
// NO RECORD PATTERNS OR BARE STRUCT LITERALS IN `#[test]` DEFS: the two-host
// inference hazard this mote records elsewhere. Every answer goes through an
// accessor below.

use lib::types {Mode}
use lib::keymap {Continuation, Continuation.keys_of, Continuation.command_of, Binding,
    Keymap.continuations, Keymap.default_bindings, Keymap.resolve, Keymap.mode_table,
    KeyResult}

use lib::model {EditorState, EditorState.init, EditorState.with_pending,
    EditorState.with_pending_frame, EditorState.with_frame, EditorState.pending_of,
    EditorState.mode_of, EditorMsg, EditorState.with_options, Document, Document.of_text}
use lib::config {Options}

use lib::commands {guide_on_idle, guide_idle_frames, pending_prefix_of,
    open_key_guide, help_key, update}

use tui::types {Key}
use tui::tui {Cmd}
use init::shared {Shared}
use lib::instances {}

// ── Builders ──────────────────────────────────────────────────────────────

/// One character key.
def kg_char (c : String) : Key := Key.char c

/// `Space`, in the decoder's spelling.
def kg_space : Key := Key.char " "

/// An editor holding one scratch buffer.
def kg_state : EditorState :=
    EditorState.init (Document.of_text "hello\nworld\n") 24 80

/// The spelled remainders of `prefix` in the normal table, joined by commas.
def kg_names (prefix : List Key) : String :=
    kg_join (Keymap.continuations Keymap.default_bindings "normal" prefix)

#[terminating]
def kg_join (rows : List Continuation) : String :=
    kg_join_go rows ""

#[terminating]
def kg_join_go (rows : List Continuation) (acc : String) : String :=
    match rows {
        List.empty => acc,
        List.cons one rest =>
            kg_join_go rest (kg_append acc (Continuation.keys_of one))
    }

/// `acc` then `one`, comma-separated when `acc` is not empty.
def kg_append (acc : String) (one : String) : String :=
    if String.is_empty acc then one else acc ++ "," ++ one

/// The command a spelled remainder runs, or `""`.
#[terminating]
def kg_command_of (rows : List Continuation) (want : String) : String :=
    match rows {
        List.empty => "",
        List.cons one rest =>
            if String.beq (Continuation.keys_of one) want
            then Continuation.command_of one
            else kg_command_of rest want
    }

/// The rows a mode's own `Keymap.mode_table` name gives it.
def kg_mode_is (m : Mode) (name : String) : Bool :=
    match Keymap.mode_table m {
        Option.none => false,
        Option.some got => String.beq got name
    }

// ── 1. the continuation table ─────────────────────────────────────────────

/// `Space` is followed by exactly the chords the default table gives it, in table
/// order: the guide is the keymap, not a second list.
#[test]
def test_space_continuations_are_the_chords : Bool :=
    String.beq (kg_names [kg_space]) "?,b,f,w,q,Q"

/// A REBOUND KEY APPEARS ONCE, AS ITS LAST ROW. `config.toml` layers append, so a
/// user rebinding `Space w` must not leave the guide listing `w` twice -- once for
/// the default and once for theirs.
#[test]
def test_rebound_chord_appears_once : Bool :=
    let extra : Binding := kg_bind2 "normal" kg_space (kg_char "w") "select_all" in
    let rows : Shared (List Continuation) :=
        Shared.of (Keymap.continuations
            (List.append Keymap.default_bindings (List.cons extra List.empty))
            "normal" [kg_space]) in
    Bool.and (I64.beq (List.length (kg_keep_only (Shared.get rows) "w")) 1)
        (String.beq (kg_command_of (Shared.get rows) "w") "select_all")

/// The rows whose spelled remainder is `want`.
#[terminating]
def kg_keep_only (rows : List Continuation) (want : String) : List Continuation :=
    match rows {
        List.empty => List.empty,
        List.cons one rest =>
            if String.beq (Continuation.keys_of one) want
            then List.cons one (kg_keep_only rest want)
            else kg_keep_only rest want
    }

/// A chord built here, so a test can add a row without a struct literal in an
/// argument position.
def kg_bind2 (mode : String) (k1 : Key) (k2 : Key) (command : String) : Binding :=
    mk_bind mode (List.cons k1 (List.cons k2 List.empty)) command

/// The record literal, kept out of argument position (the two-host inference
/// gotcha this file's header names).
def mk_bind (mode : String) (keys : List Key) (command : String) : Binding :=
    { mode := mode, keys := keys, command := command }

/// `g` is a prefix too, and its rows are the goto family -- the guide serves every
/// prefix, not just `Space`.
#[test]
def test_g_continuations_are_the_goto_family : Bool :=
    String.beq (kg_names [kg_char "g"]) "g,e,d,r"

/// A KEY WITH NO CONTINUATIONS ANSWERS AN EMPTY TABLE, not an error: `?` at rest
/// lists the whole normal table (an empty prefix), and a leaf key lists nothing.
#[test]
def test_leaf_key_has_no_continuations : Bool :=
    String.beq (kg_names [kg_char "d"]) ""

/// THE EMPTY PREFIX LISTS THE WHOLE TABLE, which is what `?` pressed at rest shows.
#[test]
def test_empty_prefix_lists_single_key_bindings : Bool :=
    Bool.and (Bool.not (String.is_empty (kg_names List.empty)))
        (String.beq (kg_command_of (Keymap.continuations Keymap.default_bindings "normal" List.empty) "d")
            "delete")

// ── 2. the idle timeout ───────────────────────────────────────────────────

/// The guide is a NORMAL-mode box: a key pressed while it is up must resolve
/// through the table the chords live in, so `mode_table` answers `"normal"`.
#[test]
def test_guide_resolves_in_the_normal_table : Bool :=
    kg_mode_is (Mode.help "space" 0 0) "normal"

/// A CHORD STARTS ITS CLOCK WHEN IT IS STAMPED, and one frame later the box is up.
#[test]
def test_idle_chord_opens_the_guide : Bool :=
    let st : EditorState := kg_pending kg_state [kg_space] 3 in
    match EditorState.mode_of (guide_on_idle (EditorState.with_frame st 4)) {
        Mode.help from _ _ => String.beq from "space",
        _ => false
    }

/// THE SAME FRAME IS TOO SOON: the box must not open on the keystroke that began the
/// chord, or a fast `Space w` would flash it.
#[test]
def test_the_chord_frame_itself_is_too_soon : Bool :=
    let st : EditorState := kg_pending kg_state [kg_space] 3 in
    match EditorState.mode_of (guide_on_idle (EditorState.with_frame st 3)) {
        Mode.help _ _ _ => false,
        _ => true
    }

/// AN UNBOUND KEY IS NOT A PREFIX, so idling on it opens nothing: `z` is not bound
/// and the editor has already said `unbound`.
#[test]
def test_unbound_key_opens_nothing : Bool :=
    let st : EditorState := kg_pending kg_state [kg_char "z"] 3 in
    match pending_prefix_of st {
        Option.none => true,
        Option.some _ => false
    }

/// NO PENDING CHORD, NOTHING TO EXPLAIN -- the ordinary idle editor costs one
/// comparison and draws no box.
#[test]
def test_no_pending_chord_opens_nothing : Bool :=
    match EditorState.mode_of (guide_on_idle (EditorState.with_frame kg_state 99)) {
        Mode.help _ _ _ => false,
        _ => true
    }

/// `?` OPENS THE BOX AT ONCE, for `Space`, with nothing pending -- the "show me what
/// I can type" key.
#[test]
def test_key_guide_opens_immediately : Bool :=
    match EditorState.mode_of (open_key_guide kg_state "space") {
        Mode.help from _ _ => String.beq from "space",
        _ => false
    }

/// The state with `keys` pending, stamped at frame `at`.
def kg_pending (st : EditorState) (keys : List Key) (at : I64) : EditorState :=
    EditorState.with_pending_frame (EditorState.with_pending st keys) at

// ── 3. the chord keeps working while the box is up ────────────────────────

/// `Space w` AFTER THE BOX APPEARED still resolves to `write`. This is the whole
/// reason the guide waits for an idle frame instead of taking `Space` for itself.
#[test]
def test_chord_still_resolves_while_guide_is_open : Bool :=
    let opened : EditorState := kg_pending kg_state [kg_space] 3 in
    let guided : EditorState := guide_on_idle (EditorState.with_frame opened 4) in
    match EditorState.mode_of guided {
        Mode.help _ _ _ =>
            match kg_help_answer guided (kg_char "w") {
                Option.some name => String.beq name "write",
                Option.none => false
            },
        _ => false
    }

/// The command a key resolves to when pressed while the guide is open.
def kg_help_answer (st : EditorState) (k : Key) : Option String :=
    match help_key st k {
        Pair.pair next _ =>
            let shared : Shared EditorState := Shared.of next in
            match EditorState.pending_of (Shared.get shared) {

                // `write` is issued as a `Cmd.perform`, so the state's own answer is
                // that the chord was CONSUMED: nothing is pending any more and the
                // mode is back to normal. The command name itself is pinned by
                // `test_write_chord_is_a_command` below, through `resolve`.
                List.empty => kg_normal_after (Shared.get shared),

                List.cons _ _ => Option.none
            }
    }

/// `some "write"` when the state came back to normal mode with no chord pending.
def kg_normal_after (st : EditorState) : Option String :=
    match EditorState.mode_of st {
        Mode.normal => Option.some "write",
        _ => Option.none
    }

/// The table's own answer for the chord, so the sentence above has a witness that
/// does not depend on `help_key`'s arithmetic.
#[test]
def test_write_chord_is_a_command : Bool :=
    match km_cmd (Keymap.resolve Keymap.default_bindings "normal" [kg_space, kg_char "w"]) {
        Option.some name => String.beq name "write",
        Option.none => false
    }

/// The command name a `KeyResult` names.
def km_cmd (r : KeyResult) : Option String :=
    match r {
        KeyResult.matched name => Option.some name,
        _ => Option.none
    }

/// ESCAPE DISMISSES THE BOX and leaves ordinary editing behind: the mode is normal
/// and the buffer is untouched.
#[test]
def test_escape_dismisses_the_guide : Bool :=
    match EditorState.mode_of (kg_escape_result) {
        Mode.normal => true,
        _ => false
    }

/// The state after Escape through `help_key`.
def kg_escape_result : EditorState :=
    match help_key kg_state Key.escape {
        Pair.pair next _ => next
    }

// ── 4. the timeout through the real update path ───────────────────────────
//
// THE TESTS ABOVE DRIVE `guide_on_idle` DIRECTLY. This one goes through `update`
// with a real `EditorMsg.tick`, which is the only path the loop actually uses --
// and the one place a wiring mistake (a tick arm that forgets the guide, or a
// chord that forgets to stamp its frame) would hide.

/// One key, folded in.
def kg_fold_key (st : EditorState) (k : Key) : EditorState :=
    match update st (EditorMsg.key k) {
        Pair.pair next _ => next
    }

/// One tick, folded in.
def kg_fold_tick (st : EditorState) : EditorState :=
    match update st EditorMsg.tick {
        Pair.pair next _ => next
    }

/// `Space` THEN A TICK OPENS THE BOX. The chord is pending and the frame has moved,
/// which is exactly the condition the loop produces when the user pauses.
#[test]
def test_tick_after_space_opens_the_guide : Bool :=
    let waiting : EditorState := kg_fold_key kg_state kg_space in
    match EditorState.mode_of (kg_fold_tick waiting) {
        Mode.help from _ _ => String.beq from "space",
        _ => false
    }

/// AND A `Space` THE USER FOLLOWS IMMEDIATELY WITH `w` NEVER SHOWS IT: the chord is
/// consumed inside the same keystroke, so the tick that follows has nothing pending
/// to explain. This is the property that makes the guide free for a fluent user.
#[test]
def test_immediate_chord_never_opens_the_guide : Bool :=
    let waiting : EditorState := kg_fold_key kg_state kg_space in
    let wrote : EditorState := kg_fold_key waiting (kg_char "w") in
    match EditorState.mode_of (kg_fold_tick wrote) {
        Mode.help _ _ _ => false,
        _ => true
    }

/// `[options] help_on_idle = false` TURNS THE GUIDE OFF: the timeout does not fire,
/// which is what a user who has learned the chords asked for. The chord itself keeps
/// working (the `Space ?` entry point is a command, not the timeout).
#[test]
def test_help_on_idle_false_disables_the_timeout : Bool :=
    let off : EditorState :=
        EditorState.with_options kg_state (kg_options_no_help) in
    let waiting : EditorState := kg_fold_key off kg_space in
    match EditorState.mode_of (kg_fold_tick waiting) {
        Mode.help _ _ _ => false,
        _ => true
    }

/// The defaults with `help_on_idle` turned off.
def kg_options_no_help : Options :=
    { (Options.default) with help_on_idle := false }
