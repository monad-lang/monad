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
    open_key_guide, help_key, update, chord_timeout_frames, chord_dropped_status,
    EditorState.in_help}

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
///
/// `h` and `c` are the Helix spellings of hover and completion, and they sit where the
/// table puts them -- after `f`, before `w` -- because the guide renders in binding order
/// rather than sorting. Adding a chord anywhere in the table has to move this string, and
/// that is the point: it is the assertion that the guide and the keymap cannot drift.
#[test]
def test_space_continuations_are_the_chords : Bool :=
    String.beq (kg_names [kg_space]) "?,b,f,h,c,w,q,Q"

/// A REBOUND KEY APPEARS ONCE, AS ITS LAST ROW. `config.toml` layers append, so a
/// user rebinding `Space w` must not leave the guide listing `w` twice -- once for
/// the default and once for theirs.
#[test]
def test_rebound_chord_appears_once : Bool :=
    let extra : Binding := kg_bind2 "normal" kg_space (kg_char "w") "select_all" in
    let rows := Keymap.continuations
        (List.append Keymap.default_bindings (List.cons extra List.empty))
        "normal" [kg_space] in
    Bool.and (I64.beq (List.length (kg_keep_only rows "w")) 1)
        (String.beq (kg_command_of rows "w") "select_all")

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
//
// THIS IS THE SECTION THE WHOLE IDLE DESIGN RESTS ON, and it was asserting the wrong
// thing: the test that used to live here asked only whether the mode came back to
// `normal` after `w`, which a BARE `w` -- `select_next_word` -- satisfies just as well
// as `Space w`. It passed while `open_due_guide` was clearing `pending`, i.e. while
// `Space w` had in fact stopped writing. The tests below read the STATUS ROW that
// `cmd_write` leaves, which is the only cheap witness that tells the two apart --
// `kg_pressed_wrote` says why the obvious two do not work.

/// `Space w` AFTER THE BOX APPEARED still writes: the chord outlived the box.
#[test]
def test_chord_still_resolves_while_guide_is_open : Bool :=
    let opened : EditorState := kg_pending kg_state [kg_space] 3 in
    let guided : EditorState := guide_on_idle (EditorState.with_frame opened 4) in
    match EditorState.mode_of guided {
        Mode.help _ _ _ => kg_pressed_wrote guided (kg_char "w"),
        _ => false
    }

/// THE BOX DOES NOT EAT THE CHORD IT EXPLAINS: after opening, `pending` is still the
/// prefix. This is the state-level half of the test above -- it fails if
/// `open_due_guide` ever goes back to `EditorState.with_mode`.
#[test]
def test_guide_keeps_the_chord_pending : Bool :=
    let opened : EditorState := kg_pending kg_state [kg_space] 3 in
    let guided : EditorState := guide_on_idle (EditorState.with_frame opened 4) in
    match EditorState.pending_of guided {
        List.cons one rest =>
            match rest {
                List.empty => List.length (EditorState.pending_of guided) == 1,
                _ => false
            },
        List.empty => false
    }

/// YOUR REPORT, EXACTLY: `Space`, the box appears, then a LONG pause, then `w`. The
/// `w` is still the second key of the chord, so it writes -- the guide must not turn
/// into a box that has quietly stopped listening to the chord it describes.
///
/// The pause is `chord_timeout_frames - 1` ticks: `Space` landed on frame 0, so after
/// `n` ticks the chord is `n` frames old, and `n = budget - 1` is the LAST age that
/// still completes. One tick more is the test below.
#[test]
def test_late_key_is_still_a_chord : Bool :=
    let opened : EditorState := kg_pending kg_state [kg_space] 0 in
    let guided : EditorState := kg_guide_ticks opened (chord_timeout_frames - 1) in
    match EditorState.mode_of guided {
        Mode.help _ _ _ => kg_pressed_wrote guided (kg_char "w"),
        _ => false
    }

/// `n` ticks folded through `update`, which is the loop's own path.
#[terminating]
def kg_guide_ticks (st : EditorState) (n : I64) : EditorState :=
    if Bool.not (0 < n)
    then st
    else kg_guide_ticks (kg_fold_tick st) (n - 1)

/// Whether the key pressed under the guide ran `Space w` -- i.e. whether `write`
/// reached `cmd_write` -- read off the STATUS LINE.
///
/// THE STATUS LINE IS THE WITNESS, and this took two attempts to get right. The mode
/// is not one: `key_name` re-enters normal for both `write` and the bare
/// `select_next_word`, which is how the original test passed while `Space w` had
/// stopped writing. Neither is `pending`: it is empty either way, because a completed
/// chord is consumed. `cmd_write` on this fixture (`Document.of_text`, no path) sets
/// `no_path_status`, and NOTHING a bare `w` does touches the status row -- so the two
/// readings are distinguishable without inventing a field for the test's benefit.
def kg_pressed_wrote (st : EditorState) (k : Key) : Bool :=
    match help_key st k {
        Pair.pair next _ => String.beq (EditorState.status_of next) EditorState.no_path_status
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

// ── 5. the chord's own deadline ───────────────────────────────────────────
//
// THE GUIDE'S TIMEOUT OPENS THE BOX; THIS ONE ENDS THE CHORD. Without it a prefix
// pressed and abandoned stayed armed forever -- the box sat there with no way out but
// Escape, and a key pressed a minute later was still read as the second key of a chord
// the user had long forgotten. Ten seconds (`chord_timeout_frames` at 250 ms) is the
// compromise the plan records: long enough to read the guide, short enough to bound.

/// A CHORD LEFT ALONE LONG ENOUGH IS DROPPED, and the box goes with it: the mode is
/// back to normal, nothing is pending, and the status row says why.
#[test]
def test_the_guide_expires_the_chord : Bool :=
    let waiting : EditorState := kg_fold_key kg_state kg_space in
    let abandoned : EditorState := kg_guide_ticks waiting chord_timeout_frames in
    Bool.and (Bool.not (EditorState.in_help abandoned))
        (List.is_empty (EditorState.pending_of abandoned))

/// THE TIMEOUT IS ANNOUNCED, not silent: an expired chord puts its reason on the status
/// row, so a key that did nothing says why. Escape is the deliberate cancel and stays
/// quiet; this is the editor giving up, and a mystery is worse than a message.
#[test]
def test_the_dropped_chord_says_so : Bool :=
    let waiting : EditorState := kg_fold_key kg_state kg_space in
    let abandoned : EditorState := kg_guide_ticks waiting chord_timeout_frames in
    String.beq (EditorState.status_of abandoned) chord_dropped_status

/// THE DEADLINE IS EXACT: one tick short of the budget keeps the chord and the box, and
/// the tick that reaches the budget drops both. The boundary is pinned from both sides,
/// because an off-by-one here is invisible until a user waits exactly the wrong amount.
///
/// THE ARITHMETIC, stated once so no reader has to reconstruct it: `Space` landed on
/// frame 0, so after `n` ticks the chord is `n` frames old. `chord_expired` fires when
/// `frame - pending_frame` is NOT less than the budget, i.e. at age `budget`.
#[test]
def test_expiry_waits_for_the_whole_budget : Bool :=
    let waiting : EditorState := kg_fold_key kg_state kg_space in
    let under : EditorState := kg_guide_ticks waiting (chord_timeout_frames - 1) in
    let at_budget : EditorState := kg_fold_tick under in
    Bool.and
        (Bool.and (EditorState.in_help under)
            (Bool.not (List.is_empty (EditorState.pending_of under))))
        (List.is_empty (EditorState.pending_of at_budget))

/// THE BOX DOES NOT RE-OPEN ON ITS OWN CLOCK: once open, further ticks leave the mode
/// alone. With the chord now surviving the box, an unguarded `guide_due` would rebuild
/// `Mode.help` every tick and reset the scroll under a reader.
#[test]
def test_the_open_box_is_not_reopened : Bool :=
    let waiting : EditorState := kg_fold_key kg_state kg_space in
    let guided : EditorState := kg_fold_tick waiting in
    match EditorState.mode_of guided {
        Mode.help from _ _ =>
            match EditorState.mode_of (kg_guide_ticks guided 3) {
                // The same `from`, and still `help` -- not rebuilt to the home row.
                Mode.help from_again _ _ => String.beq from from_again,
                _ => false
            },
        _ => false
    }

/// EXPIRY APPLIES EVEN WHEN THE GUIDE IS OFF: `help_on_idle = false` hides the box, it
/// does not make a forgotten prefix live forever.
#[test]
def test_a_stale_chord_expires_with_the_guide_off : Bool :=
    let off : EditorState :=
        EditorState.with_options kg_state (kg_options_no_help) in
    let waiting : EditorState := kg_fold_key off kg_space in
    List.is_empty (EditorState.pending_of (kg_guide_ticks waiting chord_timeout_frames))
