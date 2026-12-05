// Phase 2's buffer browser gate: the rows, the filter, and the accept.
//
// THE THREE THINGS THAT CAN BE WRONG IN A WAY A USER WOULD FEEL:
//
//   1. WHICH BUFFER AN ACCEPT OPENS. The rows are names and the accept needs an
//      index, and two scratch buffers share the name `[scratch]` -- so a name-keyed
//      lookup would open the wrong one. Every accept test here builds a state with
//      more than one buffer and asserts the FOCUSED INDEX, not the name.
//   2. THE FILTER, including the highlight reset. Ranking reorders, so an accept
//      that kept the old highlight index would open the buffer that moved into that
//      position rather than the one the user was looking at.
//   3. THE HOME ROW. `Space b` opens on the CURRENT buffer, so Enter on an untouched
//      browser is "stay here" rather than a jump.
//
// NO RECORD PATTERNS OR BARE STRUCT LITERALS IN `#[test]` DEFS (the two-host
// inference hazard). Every row's fields go through the `BufferEntry` accessors.

use init::shared {Shared}
use lib::types {Mode}
use lib::types {Mode, Change}
use lib::model {EditorState, EditorState.init, EditorState.mode_of, EditorState.active_of,
    EditorState.with_doc_added, EditorState.with_active, EditorState.buffer_entries,
    EditorState.active_doc, EditorState.with_active_doc, EditorState.with_selections, EditorMsg,

    BufferEntry, BufferEntry.index_of, BufferEntry.name_of, BufferEntry.dirty_of,
    Document, Document.of_text, Document.of_file}
use lib::selection {Selections.cursor}
use lib::transaction {Transaction.apply}
use lib::keymap {Keymap.mode_table}

use lib::picker {Browser.rank, Browser.nth}
use lib::commands {open_buffer_browser, browser_rows, browser_default, cmd_browser_accept,
    cmd_browser_dismiss, cmd_browser_next, cmd_browser_prev, browser_home, update}

use tui::types {Key}
use tui::tui {Cmd}
use lib::instances {}

// ── Builders ──────────────────────────────────────────────────────────────

/// A state with ONE scratch buffer.
def bb_state : EditorState :=
    EditorState.init (Document.of_text "one") 24 80

/// A state with `paths` open, the FIRST one focused.
def bb_with (paths : List String) : EditorState :=
    // THE LIST IS READ TWICE (its head, its tail) and a `List` is not `Copy`.
    let shared : Shared (List String) := Shared.of paths in
    bb_go (EditorState.init (Document.of_file (bb_head (Shared.get shared)) "") 24 80)
        (bb_tail (Shared.get shared))

/// The first of `paths` (the state's seed buffer).
def bb_head (paths : List String) : String :=
    match paths {
        List.empty => "",
        List.cons one _ => one
    }

/// `paths` without the head.
def bb_tail (paths : List String) : List String :=
    match paths {
        List.empty => List.empty,
        List.cons _ rest => rest
    }

/// Add each of `paths` as a further buffer.
#[terminating]
def bb_go (st : EditorState) (paths : List String) : EditorState :=
    match paths {
        List.empty => st,
        List.cons one rest => bb_go (EditorState.with_doc_added st (Document.of_file one "")) rest
    }

/// Three named buffers, the middle one focused.
def bb_three : EditorState :=
    EditorState.with_active (bb_with ["a.mo", "b.mo", "c.mo"]) 1

/// The names of `ranked`, joined by commas.
def bb_names (ranked : List BufferEntry) : String :=
    bb_names_go ranked ""

#[terminating]
def bb_names_go (ranked : List BufferEntry) (acc : String) : String :=
    match ranked {
        List.empty => acc,
        List.cons one rest => bb_names_go rest (bb_append acc (BufferEntry.name_of one))
    }

/// `acc` then `one`, comma-separated when `acc` is not empty.
def bb_append (acc : String) (one : String) : String :=
    if String.is_empty acc then one else acc ++ "," ++ one

/// The focused buffer's index.
def bb_active (st : EditorState) : I64 := EditorState.active_of st

// ── 1. the rows ───────────────────────────────────────────────────────────

/// EVERY OPEN BUFFER IS A ROW, in document order for an empty filter.
#[test]
def test_unfiltered_rows_are_the_buffers : Bool :=
    String.beq (bb_names (browser_rows bb_three "")) "a.mo,b.mo,c.mo"

/// A SCRATCH BUFFER IS NAMED `[scratch]`, the status line's own spelling.
#[test]
def test_scratch_buffer_has_a_name : Bool :=
    String.beq (bb_names (browser_rows bb_state "")) "[scratch]"

/// A DIRTY BUFFER CARRIES THE `[+]` MARKER, so a browser accept is not a way to leave
/// unsaved work behind unknowingly.
#[test]
def test_dirty_buffer_is_marked : Bool :=
    String.beq (bb_names (browser_rows (bb_dirty_state) "")) "a.mo [+]"

/// One buffer with an unsaved edit, so its row carries the `[+]` marker.
///
/// THE EDIT GOES THROUGH `Transaction.apply`, the one editing funnel: a hand-built
/// `History` with `current /= saved` would be a second way to be dirty, and the marker
/// would then be testing that constructor rather than the rule.
def bb_dirty_state : EditorState :=
    bb_edited (EditorState.init (Document.of_file "a.mo" "x\n") 24 80)

/// The state after one insertion at offset 0.
def bb_edited (st : EditorState) : EditorState :=
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc =>
            match Transaction.apply doc (Selections.cursor 0) (List.cons bb_change List.empty) {
                Result.err _ => st,
                Result.ok grown =>
                    match grown {
                        Pair.pair next sel =>
                            EditorState.with_selections (EditorState.with_active_doc st next) sel
                    }
            }
    }

/// An insertion at the buffer's start.
def bb_change : Change :=
    { start := 0, stop := 0, text := "y" }

/// The rows carry the buffer INDEX, which is what a name cannot give back.
#[test]
def test_rows_carry_their_index : Bool :=
    match Browser.nth (browser_rows bb_three "") 2 {
        Option.none => false,
        Option.some row => I64.beq (BufferEntry.index_of row) 2
    }

// ── 2. the filter ─────────────────────────────────────────────────────────

/// A filter narrows to the matching buffers.
#[test]
def test_filter_narrows : Bool :=
    String.beq (bb_names (browser_rows bb_three "b.mo")) "b.mo"

/// A FILTER THAT MATCHES NOTHING IS AN EMPTY LIST, which is what makes the accept
/// report rather than open.
#[test]
def test_filter_can_match_nothing : Bool :=
    List.is_empty (browser_rows bb_three "zzz")

/// THE FILTER IS A SUBSEQUENCE, so `am` reaches `a.mo` -- the fuzzy tier
/// `Picker.score` owns, reused rather than re-implemented.
///
/// THE FILTER'S BYTES MUST APPEAR IN ORDER, not adjacently, which is the tier that
/// makes a browser worth typing in. (`ac` would NOT match `a.mo`: there is no `c` in
/// it, and the first draft of this test expected otherwise -- the tier is a
/// subsequence, not a "contains any of these letters".)
#[test]
def test_filter_is_fuzzy : Bool :=
    String.beq (bb_names (browser_rows bb_three "am")) "a.mo"

/// THE HIGHLIGHT RESETS ON A KEYSTROKE, because ranking reorders: a stale index would
/// point at a different buffer after one character.
#[test]
def test_typing_resets_the_highlight : Bool :=
    match browser_default bb_browser_open (Key.char "c") "b" 2 {
        Option.none => false,
        Option.some step =>
            match step {
                Pair.pair next _ => bb_selected_is next 0
            }
    }

/// The browser open on `bb_three`, its highlight moved off the home row.
def bb_browser_open : EditorState :=
    bm_move_to (open_buffer_browser bb_three) 2

/// `st`'s browser mode has `want` as its highlight.
def bb_selected_is (st : EditorState) (want : I64) : Bool :=
    match EditorState.mode_of st {
        Mode.browser _ selected => I64.beq selected want,
        _ => false
    }

/// The highlight moved to `want` by folding `next` that many times.
#[terminating]
def bm_move_to (st : EditorState) (want : I64) : EditorState :=
    if I64.beq (bb_selected_now st) want
    then st
    else bm_move_to (bm_step st cmd_browser_next) want

/// The browser's highlight, or 0 outside it.
def bb_selected_now (st : EditorState) : I64 :=
    match EditorState.mode_of st {
        Mode.browser _ selected => selected,
        _ => 0
    }

/// One command folded in.
def bm_step (st : EditorState) (run : EditorState -> Pair EditorState (Cmd EditorMsg))
    : EditorState :=
    match run st {
        Pair.pair next _ => next
    }

// ── 3. the accept ─────────────────────────────────────────────────────────

/// `Space b` OPENS ON THE CURRENT BUFFER, so Enter with no typing stays put.
#[test]
def test_browser_opens_on_the_current_buffer : Bool :=
    I64.beq (browser_home bb_three) 1

/// ENTER ON AN UNTOUCHED BROWSER LEAVES THE FOCUS WHERE IT WAS -- the "opened by
/// mistake" case is dismissed with one more Enter.
#[test]
def test_accept_without_moving_stays_put : Bool :=
    I64.beq (bb_active (bm_step (open_buffer_browser bb_three) cmd_browser_accept)) 1

/// THE ACCEPT OPENS THE HIGHLIGHTED BUFFER, by INDEX: moving down once and accepting
/// focuses buffer 2.
#[test]
def test_accept_focuses_the_highlighted_buffer : Bool :=
    I64.beq (bb_active (bm_step (bm_step (open_buffer_browser bb_three) cmd_browser_next)
        cmd_browser_accept)) 2

/// ... AND THE MODE RETURNS TO NORMAL, so the next keystroke edits rather than
/// filtering.
#[test]
def test_accept_leaves_the_browser : Bool :=
    match EditorState.mode_of (bm_step (open_buffer_browser bb_three) cmd_browser_accept) {
        Mode.normal => true,
        _ => false
    }

/// A FILTERED ACCEPT OPENS THE ROW THE FILTER RANKED FIRST, not the buffer whose
/// index happened to match the highlight.
#[test]
def test_accept_after_filter_focuses_the_match : Bool :=
    let opened : EditorState := open_buffer_browser bb_three in
    let typed : EditorState := bb_type opened "c.mo" in
    I64.beq (bb_active (bm_step typed cmd_browser_accept)) 2

/// Type `text` into the browser's filter one character at a time.
#[terminating]
def bb_type (st : EditorState) (text : String) : EditorState :=
    match String.to_list text {
        List.empty => st,
        List.cons b rest =>
            bb_type (bb_typed_one st b) (String.from_list rest)
    }

/// One character folded through the browser's default case.
def bb_typed_one (st : EditorState) (b : U8) : EditorState :=
    let k : Key := Key.char (String.from_list (List.cons b List.empty)) in
    match EditorState.mode_of st {
        Mode.browser query selected =>
            match browser_default st k query selected {
                Option.none => st,
                Option.some step =>
                    match step {
                        Pair.pair next _ => next
                    }
            },
        _ => st
    }

/// A FILTER THAT MATCHES NOTHING REPORTS RATHER THAN FOCUSING SOMETHING: the focus is
/// unchanged and the browser stays open.
#[test]
def test_accept_with_no_match_reports : Bool :=
    let opened : EditorState := open_buffer_browser bb_three in
    let typed : EditorState := bb_type opened "zzz" in
    let accepted : EditorState := bm_step typed cmd_browser_accept in
    Bool.and (I64.beq (bb_active accepted) 1) (bb_selected_is accepted 0)

/// ESCAPE CLOSES THE BROWSER AND LEAVES THE FOCUS ALONE.
#[test]
def test_dismiss_leaves_the_focus : Bool :=
    let opened : EditorState := bm_step (open_buffer_browser bb_three) cmd_browser_next in
    let closed : EditorState := bm_step opened cmd_browser_dismiss in
    Bool.and (I64.beq (bb_active closed) 1) (bb_mode_normal closed)

/// `st` is in normal mode.
def bb_mode_normal (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.normal => true,
        _ => false
    }

/// THE BROWSER IS IN ITS OWN KEY TABLE, so its arrows mean "move the highlight" and
/// not "move the caret".
#[test]
def test_browser_has_its_own_table : Bool :=
    match Keymap.mode_table (Mode.browser "" 0) {
        Option.none => false,
        Option.some got => String.beq got "browser"
    }

/// Moving up from the first row stays on it (the highlight clamps rather than
/// wrapping, unlike `:bn` -- a list's ends are visible, so wrapping in a list is a
/// surprise).
#[test]
def test_highlight_clamps_at_the_top : Bool :=
    I64.beq (bb_selected_now (bm_step (open_buffer_browser bb_three) cmd_browser_prev)) 0

// ── 4. the whole interaction through `update` ─────────────────────────────
//
// THE TESTS ABOVE CALL THE COMMANDS DIRECTLY. These fold real keys through
// `update`, which is the only path the loop uses and the one place a missing
// binding, a wrong key table or a default case in the wrong mode would hide.

/// One key folded through `update`.
def bb_key (st : EditorState) (k : Key) : EditorState :=
    match update_key_msg st k {
        Pair.pair next _ => next
    }

/// The `EditorMsg.key` wrapper, named so the fold above stays one line.
def update_key_msg (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    update st (EditorMsg.key k)

/// `Space b` OPENS THE BROWSER through the real keymap: the chord resolves to
/// `buffer_browser`, which sets the mode.
#[test]
def test_space_b_opens_the_browser : Bool :=
    let opened : EditorState := bb_key (bb_key bb_three (Key.char " ")) (Key.char "b") in
    match EditorState.mode_of opened {
        Mode.browser _ selected => I64.beq selected 1,
        _ => false
    }

/// AN ARROW MOVES THE HIGHLIGHT, through the browser's own table.
#[test]
def test_down_moves_the_highlight : Bool :=
    let opened : EditorState := bb_key (bb_key bb_three (Key.char " ")) (Key.char "b") in
    bb_selected_is (bb_key opened Key.down) 2

/// A TYPED LETTER NARROWS THE FILTER, through the default case.
#[test]
def test_typed_letter_filters : Bool :=
    let opened : EditorState := bb_key (bb_key bb_three (Key.char " ")) (Key.char "b") in
    let typed : EditorState := bb_key opened (Key.char "c") in
    match EditorState.mode_of typed {
        Mode.browser query _ => String.beq query "c",
        _ => false
    }

/// ENTER FOCUSES THE HIGHLIGHTED BUFFER AND CLOSES THE BOX -- the whole point, in one
/// test.
#[test]
def test_enter_focuses_and_closes : Bool :=
    let opened : EditorState := bb_key (bb_key bb_three (Key.char " ")) (Key.char "b") in
    let moved : EditorState := bb_key opened Key.down in
    let accepted : EditorState := bb_key moved Key.enter in
    Bool.and (I64.beq (bb_active accepted) 2) (bb_mode_normal accepted)

/// ESCAPE CLOSES IT WITHOUT MOVING, through the table's `browser_dismiss` row.
#[test]
def test_escape_closes_the_browser : Bool :=
    let opened : EditorState := bb_key (bb_key bb_three (Key.char " ")) (Key.char "b") in
    let moved : EditorState := bb_key opened Key.down in
    let closed : EditorState := bb_key moved Key.escape in
    Bool.and (I64.beq (bb_active closed) 1) (bb_mode_normal closed)
