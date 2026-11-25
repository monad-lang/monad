/// Pane geometry: the rectangles a click and a directional focus need.
///
/// THE GATE IS `test_a_click_places_the_caret_in_the_clicked_pane`, with
/// `test_three_panes_in_a_grid_focus_by_direction` beside it. Both need every pane's
/// RECTANGLE, which existed only inside the layout pass until this landed: a click could
/// not be resolved to a pane (let alone a byte) and `Ctrl-w h`/`k` had to mean "previous
/// pane" because a direction was mapped onto the tree's index order.
///
/// THE RECTS ARE CHECKED AGAINST THE LAYOUT ITSELF, not against hand-computed numbers
/// where that is possible: a rect computed by a different rule than the one painted is
/// the one bug a click handler must not have.
use lib::model {Document, EditorState, EditorState.init, EditorState.with_split,
    EditorState.with_focus, EditorState.focus_of, EditorState.active_of,
    EditorState.selections_of, EditorState.with_mode, EditorState.drag_anchor_of,
    EditorMsg, on_event}
use lib::commands {update}
use lib::view {ply_pane_rects, ply_pane_at_point, ply_pane_direction, ply_rect_has}
use lib::pane {pane_at, pane_on, pane_doc, split_focused, panes_of}
use lib::types {Selections, SplitTree, Pane, Mode}
use lib::selection {Selections.cursor, Selections.primary_sel}
use tui::types {Rect, Event, MouseEvent, MouseButton, Key}

// ── fixtures ─────────────────────────────────────────────────────────────

/// A 40-line buffer, so a window can be moved without running off the end.
def pg_state : EditorState :=
    EditorState.init (Document.of_text (pg_lines 0 40)) 24 80

/// `from`..`to` lines of `"abcdefgh"`, so a column's byte is readable.
#[terminating]
def pg_lines (from : I64) (to : I64) : String :=
    if to < from
    then ""
    else String.concat (String.concat "abcdefgh" "\n") (pg_lines (from + 1) to)

/// Two panes side by side on buffer 0.
def pg_two : SplitTree :=
    let left : Pane := pane_on 0 (Selections.cursor 0) in
    let right : Pane := pane_on 0 (Selections.cursor 0) in
    split_focused (SplitTree.leaf left) 0 false right

/// Three panes as a GRID: 0 and 1 side by side on top, 2 below. The shape that makes an
/// index-order direction walk wrong.
def pg_grid : SplitTree :=
    let p0 : Pane := pane_on 0 (Selections.cursor 0) in
    let p1 : Pane := pane_on 0 (Selections.cursor 0) in
    let p2 : Pane := pane_on 0 (Selections.cursor 0) in
    let top : SplitTree := SplitTree.vsplit (SplitTree.leaf p0) (SplitTree.leaf p1) in
    SplitTree.hsplit top (SplitTree.leaf p2)

/// The split state over `tree`, focused on `focus`.
def pg_split (tree : SplitTree) (focus : I64) : EditorState :=
    EditorState.with_focus (EditorState.with_split pg_state tree) focus

// ── the rectangles ──────────────────────────────────────────────────────

/// TWO SIDE-BY-SIDE PANES SPLIT THE BODY, with one cell between them. A 24-row terminal
/// has a 23-row body (the status line takes one) and the 80 columns become 39 + 1 + 40.
#[test]
def test_two_panes_split_the_body : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let rects : List Rect := ply_pane_rects st pg_two in
    pg_two_rects_are rects

/// The first rect is the left half, the second the right, and the divider cell belongs to
/// neither.
def pg_two_rects_are (rects : List Rect) : Bool :=
    match rects {
        List.cons left rest =>
            match rest {
                List.cons right _end =>
                    Bool.and
                        (Bool.and (I64.beq left.x 0) (I64.beq left.y 0))
                        (Bool.and (I64.beq left.width 39)
                            (Bool.and (I64.beq left.height 23)
                                (Bool.and (I64.beq right.x 40)
                                    (I64.beq right.width 40))))
                ,
                List.empty => false
            },
        List.empty => false
    }

/// THE DIVIDER COLUMN IS NOBODY'S: a point in column 39 of a two-pane split belongs to
/// neither pane, so a click there must not move a caret in either buffer.
#[test]
def test_the_divider_belongs_to_no_pane : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    pg_no_pane st 5 39

/// A point on the left half is pane 0, and one on the right half is pane 1.
#[test]
def test_a_point_resolves_to_its_pane : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    // The divider is 0-based column 39, so the right pane's first cell is 40.
    Bool.and (pg_pane_is st 5 0 0) (pg_pane_is st 5 41 1)

/// THE STATUS LINE IS NOT A PANE EITHER: a click on row 23 (0-based) is off the body.
#[test]
def test_the_status_row_is_not_a_pane : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    pg_no_pane st 23 5

// ── directional focus ───────────────────────────────────────────────────

/// IN A ROW OF TWO, LEFT AND RIGHT ARE EXACT -- the case the old index-order walk also
/// got right, kept as the control.
#[test]
def test_two_panes_focus_by_direction : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    Bool.and (pg_dir_is st 0 0 1 1) (pg_dir_is st 1 0 (0 - 1) 0)

/// THE GATE FOR THE LIMITATION: in a GRID, "the pane below" is the one UNDER you, not the
/// next index. Focused on pane 0 (top left), DOWN must reach pane 2 (the bottom, full
/// width) -- while the index-order walk answered pane 1, which is beside it.
#[test]
def test_three_panes_in_a_grid_focus_by_direction : Bool :=
    let st : EditorState := pg_split pg_grid 0 in
    pg_dir_is st 0 1 0 2

/// AND FROM THE TOP RIGHT, DOWN IS STILL THE BOTTOM PANE.
#[test]
def test_a_grid_focuses_down_from_the_right : Bool :=
    let st : EditorState := pg_split pg_grid 1 in
    pg_dir_is st 1 1 0 2

/// A DIRECTION WITH NOTHING IN IT IS `none`: there is no pane ABOVE the top row, none to
/// the RIGHT of the bottom pane, and none to the LEFT of the top-left one. (`pg_grid` is 0
/// top-left, 1 top-right, 2 bottom -- so LEFT from 0 is nothing; RIGHT from 1 is nothing.)
#[test]
def test_nothing_to_the_left_of_the_top_left : Bool :=
    let st : EditorState := pg_split pg_grid 0 in
    pg_no_dir st 0 0 (0 - 1)

#[test]
def test_nothing_above_the_top_row : Bool :=
    let st : EditorState := pg_split pg_grid 0 in
    pg_no_dir st 0 (0 - 1) 0

#[test]
def test_nothing_right_of_the_bottom : Bool :=
    let st : EditorState := pg_split pg_grid 0 in
    pg_no_dir st 2 0 1

/// A DIRECTIONAL COMMAND STAYS PUT AND SAYS SO, rather than wrapping -- wrapping would
/// jump the caret across the screen. Focused on the LEFT pane, `Ctrl-w h` has nowhere to
/// go, so the focus must not land on the right one.
#[test]
def test_a_directional_command_does_not_wrap : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let after : EditorState := pg_fold_keys st [pg_ctrl "w", pg_key "h"] in
    I64.beq (EditorState.focus_of after) 0

/// AND THE SAME CHORD WHERE THERE IS SOMETHING MOVES: from the RIGHT pane, `Ctrl-w h`
/// reaches the left one.
#[test]
def test_a_directional_command_moves_when_it_can : Bool :=
    let st : EditorState := pg_split pg_two 1 in
    let after : EditorState := pg_fold_keys st [pg_ctrl "w", pg_key "h"] in
    I64.beq (EditorState.focus_of after) 0

/// A `Ctrl`-modified key.
def pg_ctrl (c : String) : Key := Key.ctrl c

/// A character key.
def pg_key (c : String) : Key := Key.char c

/// Keys folded through `update` in order.
#[terminating]
def pg_fold_keys (st : EditorState) (keys : List Key) : EditorState :=
    match keys {
        List.empty => st,
        List.cons one rest => pg_fold_keys (pg_fold_key st (EditorMsg.key one)) rest
    }

// ── the click ───────────────────────────────────────────────────────────

/// THE GATE: a click places the caret in the pane it landed in. The right pane's rect
/// starts at 0-based column 40 and its gutter takes 5 cells, so a 1-based click at column
/// 48 is text column 3; the 1-based row 4 is line 3, which starts at byte 27 -- so the
/// caret lands at 27 + 2 = 29 (the terminal is 1-based, so column 48 is 0-based 47, and
/// 47 - 40 - 5 = 2).
#[test]
def test_a_click_places_the_caret_in_the_clicked_pane : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let after : EditorState := pg_fold_key st (pg_click 4 48) in
    Bool.and (I64.beq (EditorState.focus_of after) 1) (I64.beq (pg_caret after) 29)

/// AND A CLICK IN THE LEFT PANE FOCUSES THE LEFT ONE.
#[test]
def test_a_click_focuses_the_pane_it_lands_in : Bool :=
    let st : EditorState := pg_split pg_two 1 in
    // Column 8 is 0-based 7, so text column 2 -- line 3 starts at byte 27, giving 29.
    let after : EditorState := pg_fold_key st (pg_click 4 8) in
    Bool.and (I64.beq (EditorState.focus_of after) 0) (I64.beq (pg_caret after) 29)

/// A CLICK ON A DIVIDER CHANGES NOTHING -- not even the focus. This is the refusal that
/// keeps a stray click from moving a caret in a buffer nobody pointed at.
#[test]
def test_a_click_on_the_divider_changes_nothing : Bool :=
    let st : EditorState := pg_split pg_two 1 in
    let after : EditorState := pg_fold_key st (pg_click 4 40) in
    I64.beq (EditorState.focus_of after) 1

/// A CLICK PAST THE LINE'S END LANDS AT THE END, not on the next line -- the behaviour
/// every editor has, and `Text.byte_at_col`'s own clamp. Line 1 starts at byte 9 and its
/// content is 8 bytes, so the caret lands at 9 + 8 = 17. The column must be INSIDE the
/// pane (the left half's text runs from column 5 to 38) or the click is off the body.
#[test]
def test_a_click_past_the_line_lands_at_its_end : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let after : EditorState := pg_fold_key st (pg_click 2 30) in
    I64.beq (pg_caret after) 17

/// A CLICK ON THE GUTTER LANDS AT THE LINE'S FIRST BYTE, which is how a reader selects a
/// line by its number. The 1-based row 4 is line 3, which starts at byte 27.
#[test]
def test_a_click_on_the_gutter_lands_at_the_line_start : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let after : EditorState := pg_fold_key st (pg_click 4 1) in
    I64.beq (pg_caret after) 27

/// A CLICK WHILE A DIALOG IS OPEN CHANGES NOTHING. The box covers part of the screen, so
/// a click that looks like it landed on text may have landed on the dialog; editing the
/// buffer behind a confirmation is the one thing a modal must not allow.
#[test]
def test_a_click_is_refused_while_a_dialog_is_open : Bool :=
    let asked : EditorState := pg_picker_open (pg_split pg_two 0) in
    let after : EditorState := pg_fold_key asked (pg_click 4 8) in
    Bool.and (I64.beq (EditorState.focus_of after) 0) (I64.beq (pg_caret after) 0)

/// The state with the file picker up. The `Mode` is built here rather than through a key
/// sequence, because the picker is entered by its own command and by the reference list --
/// neither of which a synthetic keystroke can reach without a directory listing.
def pg_picker_open (st : EditorState) : EditorState :=
    EditorState.with_mode st (Mode.picker "" 0)

// ── drag-select ─────────────────────────────────────────────────────────

/// A PRESS PLACES THE CARET AND REMEMBERS WHERE, so the drag that follows has an anchor.
/// Without the anchor in the state a drag could not exist at all: the press and the drag
/// are separate events, each folded on its own.
#[test]
def test_a_press_records_an_anchor : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let after : EditorState := pg_fold_key st (pg_click 4 8) in
    match EditorState.drag_anchor_of after {
        Option.none => false,
        Option.some anchor => I64.beq (pg_anchor_byte anchor) 29
    }

/// A DRAG SELECTS FROM THE ANCHOR TO THE CURSOR, and the selection's own ends say so.
#[test]
def test_a_drag_selects_from_the_anchor : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let pressed : EditorState := pg_fold_key st (pg_click 2 8) in
    let dragged : EditorState := pg_fold_key pressed (pg_drag 4 8) in
    Bool.and (I64.beq (pg_sel_anchor dragged) 11) (I64.beq (pg_sel_head dragged) 29)

/// A DRAG UPWARD KEEPS THE ANCHOR AT THE PRESS -- the one place drag differs from a
/// motion. `Selections.span` orders the two ends (right for `w`/`e`/`b`), but a drag that
/// did that would grow from the line you STARTED on rather than from the cell you pressed:
/// press on line 3 (byte 29) and drag up to line 1 (byte 11) must leave anchor 29, head 11.
#[test]
def test_a_drag_upward_keeps_the_anchor_at_the_press : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let pressed : EditorState := pg_fold_key st (pg_click 4 8) in
    let dragged : EditorState := pg_fold_key pressed (pg_drag 2 8) in
    Bool.and (I64.beq (pg_sel_anchor dragged) 29) (I64.beq (pg_sel_head dragged) 11)

/// A RELEASE ENDS THE DRAG AND LEAVES THE SELECTION. The anchor is dropped so the next drag
/// starts where its own press says, not where this one did.
#[test]
def test_a_release_keeps_the_selection_and_drops_the_anchor : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let pressed : EditorState := pg_fold_key st (pg_click 2 8) in
    let dragged : EditorState := pg_fold_key pressed (pg_drag 4 8) in
    let released : EditorState := pg_fold_key dragged (pg_release 4 8) in
    Bool.and (I64.beq (pg_sel_anchor released) 11)
        (Box.and_match (EditorState.drag_anchor_of released))

/// A DRAG WITH NO PRESS DOES NOTHING -- a lost event must not start a selection from an
/// arbitrary point.
#[test]
def test_a_drag_without_a_press_does_nothing : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let dragged : EditorState := pg_fold_key st (pg_drag 4 8) in
    I64.beq (pg_caret dragged) 0

/// A PRESS ON A DIVIDER RECORDS NO ANCHOR, so a drag beginning there extends nothing.
#[test]
def test_a_press_on_a_divider_records_no_anchor : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let after : EditorState := pg_fold_key st (pg_click 4 40) in
    match EditorState.drag_anchor_of after {
        Option.none => true,
        Option.some _ => false
    }

// ── double-click ────────────────────────────────────────────────────────

/// A SECOND CLICK IN THE SAME PLACE AND IN TIME SELECTS THE WORD. The buffer is
/// "abcdefgh" per line, so a click in its first cell selects all eight bytes: line 1 starts
/// at byte 9 and the word runs to 17.
#[test]
def test_a_double_click_selects_the_word : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let first : EditorState := pg_fold_key st (pg_click 2 6) in
    let second : EditorState := pg_fold_key first (pg_click 2 6) in
    Bool.and (I64.beq (pg_sel_anchor second) 9) (I64.beq (pg_sel_head second) 17)

/// A CLICK INSIDE THE WORD SELECTS FROM ITS START: pressing the third letter still takes
/// the whole word, because the scan walks back over the run the click landed in.
#[test]
def test_a_double_click_inside_the_word_takes_all_of_it : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let first : EditorState := pg_fold_key st (pg_click 2 8) in
    let second : EditorState := pg_fold_key first (pg_click 2 8) in
    Bool.and (I64.beq (pg_sel_anchor second) 9) (I64.beq (pg_sel_head second) 17)

/// TWO CLICKS IN DIFFERENT PLACES ARE TWO PLACEMENTS, however quick -- the byte is part of
/// what makes a double.
#[test]
def test_two_clicks_apart_are_not_a_double : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let first : EditorState := pg_fold_key st (pg_click 2 6) in
    let second : EditorState := pg_fold_key first (pg_click 4 6) in
    I64.beq (pg_sel_anchor second) (pg_sel_head second)

/// TWO CLICKS FAR APART IN TIME ARE NOT A DOUBLE: the tick advances the frame, and a click
/// after enough ticks is a fresh placement.
#[test]
def test_two_clicks_far_apart_are_not_a_double : Bool :=
    let st : EditorState := pg_split pg_two 0 in
    let first : EditorState := pg_fold_key st (pg_click 2 6) in
    let waited : EditorState := pg_tick (pg_tick (pg_tick (pg_tick first))) in
    let second : EditorState := pg_fold_key waited (pg_click 2 6) in
    I64.beq (pg_sel_anchor second) (pg_sel_head second)

/// The tick's state half, which is where the frame counter advances.
def pg_tick (st : EditorState) : EditorState :=
    pg_fold st EditorMsg.tick

// ── helpers ─────────────────────────────────────────────────────────────

/// `Option.none`, spelled as a predicate for a test body's `Bool.and`.
def Box.and_match (a : Option (Pair I64 I64)) : Bool :=
    match a {
        Option.none => true,
        Option.some _ => false
    }

/// A left drag at terminal cell `(row, col)`.
def pg_drag (row : I64) (col : I64) : EditorMsg :=
    on_event (Event.mouse (MouseEvent.drag MouseButton.left row col))

/// A left release at terminal cell `(row, col)`.
def pg_release (row : I64) (col : I64) : EditorMsg :=
    on_event (Event.mouse (MouseEvent.release MouseButton.left row col))

/// The focused selection's anchor, or -1.
def pg_sel_anchor (st : EditorState) : I64 :=
    match Selections.primary_sel (EditorState.selections_of st) {
        Option.some s => s.anchor,
        Option.none => 0 - 1
    }

/// The focused selection's head, or -1.
def pg_sel_head (st : EditorState) : I64 :=
    match Selections.primary_sel (EditorState.selections_of st) {
        Option.some s => s.head,
        Option.none => 0 - 1
    }

/// The byte half of an anchor.
def pg_anchor_byte (a : Pair I64 I64) : I64 :=
    match a {
        Pair.pair _pane byte => byte
    }

/// Whether pane `want` is the pane at cell `(row, col)`.
def pg_pane_is (st : EditorState) (row : I64) (col : I64) (want : I64) : Bool :=
    match ply_pane_at_point st (pg_tree st) row col {
        Option.none => false,
        Option.some got => I64.beq got want
    }

/// Whether no pane owns cell `(row, col)`.
def pg_no_pane (st : EditorState) (row : I64) (col : I64) : Bool :=
    match ply_pane_at_point st (pg_tree st) row col {
        Option.none => true,
        Option.some _ => false
    }

/// Whether the direction `(dr, dc)` from pane `from` names pane `want`.
def pg_dir_is (st : EditorState) (from : I64) (dr : I64) (dc : I64) (want : I64) : Bool :=
    match ply_pane_direction st (pg_tree st) from dr dc {
        Option.none => false,
        Option.some got => I64.beq got want
    }

/// Whether the direction from pane `from` names nothing.
def pg_no_dir (st : EditorState) (from : I64) (dr : I64) (dc : I64) : Bool :=
    match ply_pane_direction st (pg_tree st) from dr dc {
        Option.none => true,
        Option.some _ => false
    }

/// The tree a split state holds.
def pg_tree (st : EditorState) : SplitTree :=
    match EditorState.split_of st {
        Option.some tree => tree,
        Option.none => SplitTree.leaf (pane_on 0 (Selections.cursor 0))
    }

/// The primary head's byte offset.
def pg_caret (st : EditorState) : I64 :=
    match Selections.primary_sel (EditorState.selections_of st) {
        Option.some s => s.head,
        Option.none => 0 - 1
    }

/// A left click at terminal cell `(row, col)` -- 1-based, as a terminal reports it.
def pg_click (row : I64) (col : I64) : EditorMsg :=
    on_event (Event.mouse (MouseEvent.press MouseButton.left row col))

/// One message folded through the public `update`.
def pg_fold (st : EditorState) (msg : EditorMsg) : EditorState :=
    match update st msg {
        Pair.pair after _cmd => after
    }

/// One key folded through `update`.
def pg_fold_key (st : EditorState) (msg : EditorMsg) : EditorState := pg_fold st msg
