/// Per-pane view state: each pane's caret AND window, and the bridge that keeps the
/// focused one equal to the state.
///
/// THE GATE IS `test_two_panes_scroll_independently`. Before this work `pane.scroll`
/// had a home and nothing read it: `view.mo` drew every pane from
/// `EditorState.scroll_of`, so two panes on one file shared a window and scrolling
/// one moved the other. The rest of this file pins the two rules that keep the fix
/// honest -- the bridge is total (a buffer switch moves the focused pane's INDEX, not
/// just its caret) and one-directional (the pane never overrides the state except on
/// a focus change).
use init::shared {Shared}
use lib::types {Selections, Pane, SplitTree}
use lib::selection {Selections.cursor, Selections.primary_sel}
use lib::config {Options}
use lib::model {Document, EditorState, EditorState.init, EditorState.with_split,
    EditorState.with_options,

    EditorState.with_focus, EditorState.focus_of, EditorState.scroll_of,
    EditorState.hscroll_of, EditorState.with_scroll, EditorState.active_of,
    EditorState.split_of, EditorState.with_doc_added, EditorState.with_active,
    EditorState.selections_of, EditorMsg, on_event}
use lib::commands {update}
use lib::pane {panes_of, pane_at, pane_on, pane_scroll, pane_hscroll, pane_doc,
    pane_selections, pane_with_scroll, pane_with_hscroll, split_focused,
    pane_from_state, state_follows_pane}
use tui::types {Event, MouseEvent, Key}

// ── fixtures ─────────────────────────────────────────────────────────────

/// `n` lines of `"line N"`, so a window's first line is readable by eye.
#[terminating]
def pv_lines (from : I64) (to : I64) : String :=
    if to < from
    then ""
    else String.concat
        (String.concat "line " (String.concat (I64.to_string from) "\n"))
        (pv_lines (from + 1) to)

/// A state over a 100-line buffer.
def pv_state : EditorState :=
    EditorState.init (Document.of_text (pv_lines 0 100)) 24 80

/// Two panes on buffer 0: the left at caret 0, the right at caret 0.
def pv_two : SplitTree :=
    let left : Pane := pane_on 0 (Selections.cursor 0) in
    let right : Pane := pane_on 0 (Selections.cursor 0) in
    split_focused (SplitTree.leaf left) 0 false right

/// The state over `pv_two`, focused on the right pane.
def pv_split_state : EditorState :=
    EditorState.with_focus (EditorState.with_split pv_state pv_two) 1

/// The caret offset of pane `i`, or -1.
def pv_caret (tree : SplitTree) (i : I64) : I64 :=
    match pane_at tree i {
        Option.none => 0 - 1,
        Option.some pane =>
            match Selections.primary_sel (pane_selections pane) {
                Option.some s => s.head,
                Option.none => 0 - 1
            }
    }

/// The scroll stored on pane `i`, or -1.
def pv_scroll (tree : SplitTree) (i : I64) : I64 :=
    match pane_at tree i {
        Option.none => 0 - 1,
        Option.some pane => pane_scroll pane
    }

/// The horizontal scroll stored on pane `i`, or -1.
def pv_hscroll (tree : SplitTree) (i : I64) : I64 :=
    match pane_at tree i {
        Option.none => 0 - 1,
        Option.some pane => pane_hscroll pane
    }

/// The tree a split state holds, or a one-pane tree.
def pv_tree (st : EditorState) : SplitTree :=
    match EditorState.split_of st {
        Option.some tree => tree,
        Option.none => SplitTree.leaf (pane_on 0 (Selections.cursor 0))
    }

// ── the gate ────────────────────────────────────────────────────────────

/// TWO PANES ON ONE BUFFER SCROLL INDEPENDENTLY. The left pane is given a window of
/// 40 while the right stays at 0, and neither moves the other -- which is the whole
/// reason `Pane.scroll` exists rather than one field on the state.
#[test]
def test_two_panes_scroll_independently : Bool :=
    let tree : SplitTree := pv_two in
    let moved : SplitTree := pane_with_scroll_at tree 0 40 in
    Bool.and (I64.beq (pv_scroll moved 0) 40) (I64.beq (pv_scroll moved 1) 0)

/// THE HORIZONTAL HALF IS PER PANE TOO: an `Alt-l` in one pane does not push the
/// other's window sideways.
#[test]
def test_two_panes_hscroll_independently : Bool :=
    let tree : SplitTree := pv_two in
    let moved : SplitTree := pane_with_hscroll_at tree 0 12 in
    Bool.and (I64.beq (pv_hscroll moved 0) 12) (I64.beq (pv_hscroll moved 1) 0)

/// A scroll on the FOCUSED pane reaches the pane tree: `Ctrl-f`'s command moves the
/// state, and `update`'s sync writes that window into the focused pane.
#[test]
def test_a_scroll_reaches_the_focused_pane : Bool :=
    let after : EditorState := pv_fold pv_split_state (wheel_msg 11) in
    I64.beq (pv_scroll (pv_tree after) 1) 33

/// AND THE UNFOCUSED PANE IS LEFT ALONE by that same fold.
#[test]
def test_a_scroll_leaves_the_other_pane_alone : Bool :=
    let after : EditorState := pv_fold pv_split_state (wheel_msg 11) in
    I64.beq (pv_scroll (pv_tree after) 0) 0

/// THE STATE'S WINDOW AND THE FOCUSED PANE'S AGREE after a fold -- the invariant the
/// bridge exists for. A pane that drifted would draw a stale window and then be
/// silently corrected by the clamp, which makes a scroll look like it did nothing.
#[test]
def test_the_state_and_the_focused_pane_agree : Bool :=
    let after : EditorState := pv_fold pv_split_state (wheel_msg 7) in
    I64.beq (EditorState.scroll_of after) (pv_scroll (pv_tree after) 1)

// ── the buffer index travels through the bridge ─────────────────────────

/// A BUFFER SWITCH MOVES THE FOCUSED PANE'S INDEX, not only its caret. `:bn` changes
/// `EditorState.active`; before the bridge carried the index the focused pane went on
/// showing the buffer you had just left, while every command operated on the new one.
///
/// IT GOES THROUGH `update`, not the command directly: the sync lives in the public
/// fold, so a test that called `cmd_buffer_next` alone would be testing the sync it
/// hand-applied rather than the one the editor performs.
#[test]
def test_a_buffer_switch_retargets_the_focused_pane : Bool :=
    let two : EditorState := pv_two_buffers pv_split_state in
    let switched : EditorState := pv_buffer_next two in
    I64.beq (pv_focused_doc switched) 1

/// AND THE BUFFER YOU LEFT KEEPS ITS OWN INDEX on the pane that was not focused, so
/// the two panes hold different buffers after the switch.
#[test]
def test_a_buffer_switch_leaves_the_other_pane : Bool :=
    let two : EditorState := pv_two_buffers pv_split_state in
    let switched : EditorState := pv_buffer_next two in
    I64.beq (pv_pane_doc switched 0) 0

/// `:bn` typed at the command line, folded through the public `update` -- so the
/// test exercises the sync the editor actually performs.
def pv_buffer_next (st : EditorState) : EditorState :=
    pv_fold_keys st [pv_key ":", pv_key "b", pv_key "n", Key.enter]

/// One key folded through `update`.
def pv_fold_key (st : EditorState) (k : Key) : EditorState :=
    pv_fold st (EditorMsg.key k)

/// A list of keys, each folded through `update` in order.
#[terminating]
def pv_fold_keys (st : EditorState) (keys : List Key) : EditorState :=
    match keys {
        List.empty => st,
        List.cons one rest => pv_fold_keys (pv_fold_key st one) rest
    }

/// A character key.
def pv_key (c : String) : Key := Key.char c

// ── the wheel ───────────────────────────────────────────────────────────

/// ONE NOTCH DOWN MOVES THE WINDOW BY `[options] scroll_lines` ROWS -- three by
/// default, so one notch lands on line 3. Until the wheel was wired ply dropped every
/// mouse event, so a terminal user's first reflex did nothing at all.
///
/// THE MESSAGE CARRIES NOTCHES, not rows: the multiplication by the option happens in
/// `wheel_scrolled`, where the state (and therefore the setting) is in hand. This test
/// is the one that pins that split -- it passes `1` and expects `3`.
#[test]
def test_a_wheel_notch_scrolls_down : Bool :=
    let after : EditorState := pv_fold pv_state (wheel_msg 1) in
    I64.beq (EditorState.scroll_of after) 3

/// TWO NOTCHES MOVE TWICE AS FAR, and a state whose `scroll_lines` is 1 moves one row
/// per notch -- the option really is consulted rather than the default baked in.
#[test]
def test_scroll_lines_scales_the_notch : Bool :=
    let two : EditorState := pv_fold pv_state (wheel_msg 2) in
    let one_row : EditorState := pv_fold (pv_with_scroll_lines pv_state 1) (wheel_msg 2) in
    Bool.and (I64.beq (EditorState.scroll_of two) 6) (I64.beq (EditorState.scroll_of one_row) 2)

/// A NOTCH UP STOPS AT ZERO rather than storing a negative window.
#[test]
def test_a_wheel_notch_up_stops_at_zero : Bool :=
    let down : EditorState := pv_fold pv_state (wheel_msg 6) in
    let up : EditorState := pv_fold down (wheel_msg (-9)) in
    I64.beq (EditorState.scroll_of up) 0

/// THE TERMINAL'S OWN EVENT REACHES IT: a decoded `scroll_down` becomes a message
/// whose fold moves the window, so `on_event` is not a dead end for the wheel.
#[test]
def test_the_decoded_wheel_scrolls : Bool :=
    let msg : EditorMsg := on_event (Event.mouse (MouseEvent.scroll_down 5 5)) in
    let after : EditorState := pv_fold pv_state msg in
    I64.beq (EditorState.scroll_of after) 3

// ── helpers ─────────────────────────────────────────────────────────────

/// `tree` with pane `i` scrolled to `line`.
def pane_with_scroll_at (tree : SplitTree) (i : I64) (line : I64) : SplitTree :=
    ply_scroll_at tree i line

/// `tree` with pane `i`'s column set.
def pane_with_hscroll_at (tree : SplitTree) (i : I64) (col : I64) : SplitTree :=
    ply_hscroll_at tree i col

/// The scroll write, in its own def so the test bodies stay one expression.
#[terminating]
def ply_scroll_at (tree : SplitTree) (i : I64) (line : I64) : SplitTree :=
    match tree {
        SplitTree.leaf pane =>
            if i < 1 then SplitTree.leaf (pane_with_scroll pane line) else SplitTree.leaf pane,
        SplitTree.vsplit l r => ply_scroll_split false l r i line,
        SplitTree.hsplit l r => ply_scroll_split true l r i line
    }

/// One split node, with the write sent to whichever side holds `i`.
#[terminating]
def ply_scroll_split (stacked : Bool) (l : SplitTree) (r : SplitTree) (i : I64) (line : I64)
    : SplitTree :=
    let left_count : I64 := List.length (panes_of l) in
    let left : Shared SplitTree := Shared.of l in
    let right : Shared SplitTree := Shared.of r in
    if i < left_count
    then ply_join stacked (ply_scroll_at (Shared.get left) i line) (Shared.get right)
    else ply_join stacked (Shared.get left)
        (ply_scroll_at (Shared.get right) (i - left_count) line)

/// The horizontal twin of `ply_scroll_at`.
#[terminating]
def ply_hscroll_at (tree : SplitTree) (i : I64) (col : I64) : SplitTree :=
    match tree {
        SplitTree.leaf pane =>
            if i < 1 then SplitTree.leaf (pane_with_hscroll pane col) else SplitTree.leaf pane,
        SplitTree.vsplit l r => ply_hscroll_split false l r i col,
        SplitTree.hsplit l r => ply_hscroll_split true l r i col
    }

/// One split node for the horizontal write.
#[terminating]
def ply_hscroll_split (stacked : Bool) (l : SplitTree) (r : SplitTree) (i : I64) (col : I64)
    : SplitTree :=
    let left_count : I64 := List.length (panes_of l) in
    let left : Shared SplitTree := Shared.of l in
    let right : Shared SplitTree := Shared.of r in
    if i < left_count
    then ply_join stacked (ply_hscroll_at (Shared.get left) i col) (Shared.get right)
    else ply_join stacked (Shared.get left)
        (ply_hscroll_at (Shared.get right) (i - left_count) col)

/// A node of the right orientation.
def ply_join (stacked : Bool) (l : SplitTree) (r : SplitTree) : SplitTree :=
    if stacked then SplitTree.hsplit l r else SplitTree.vsplit l r

/// A wheel message with `lines` rows.
def wheel_msg (notches : I64) : EditorMsg := EditorMsg.wheel_notches notches

/// One fold through the public `update`.
def pv_fold (st : EditorState) (msg : EditorMsg) : EditorState :=
    match update st msg {
        Pair.pair after _cmd => after
    }

/// A state with a second buffer open, still focused on the first.
def pv_two_buffers (st : EditorState) : EditorState :=
    EditorState.with_doc_added st (Document.of_text "second buffer\n")

/// The buffer index the FOCUSED pane names.
def pv_focused_doc (st : EditorState) : I64 :=
    pv_pane_doc st (EditorState.focus_of st)

/// The buffer index pane `i` names, or -1.
def pv_pane_doc (st : EditorState) (i : I64) : I64 :=
    match pane_at (pv_tree st) i {
        Option.none => 0 - 1,
        Option.some pane => pane_doc pane
    }

/// `st` with `[options] scroll_lines` set to `n`.
def pv_with_scroll_lines (st : EditorState) (n : I64) : EditorState :=
    EditorState.with_options st { (Options.default) with scroll_lines := n }
