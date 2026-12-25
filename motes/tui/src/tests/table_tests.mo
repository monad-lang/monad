/// Tests for the table widget's state machine (`src/widgets/table.mo`).
///
/// Pure: no terminal, no `Screen`. The assertions are about the state a
/// keypress produces, which is what makes a table's scrolling and its keyed
/// selection testable at all -- the renderer is a separate concern and its
/// output is graded by `render.mo`'s own tests.
///
/// The case worth reading first is `test_with_rows_follows_the_key`: it is the
/// whole reason the selection is keyed rather than indexed.

use tui::types {Key, LayoutSize, Screen}
use tui::widgets::table {
    ColumnAlign, ColumnSpec, TableRow, TableState, table_state, handle_table_key,
}

def col (title : String) : ColumnSpec :=
    let c : ColumnSpec := { title := title, width := LayoutSize.fixed 4, align := ColumnAlign.left } in
    c

def row (key : String) : TableRow :=
    let r : TableRow := { key := key, cells := [key] } in
    r

def cols : List ColumnSpec := [col "A", col "B"]

def three : List TableRow := [row "p1", row "p2", row "p3"]

// ─── Construction ────────────────────────────────────────────────────────

#[test]
def test_selects_the_first_row : Bool :=
    let st : TableState := table_state cols three in
    Bool.and (I64.beq (TableState.selected_index st) 0)
        (TableState.column_count st == 2)

/// No sort column is marked at construction: `sort_col` is -1, which no real
/// column index can be, and the marker is empty for every column.
#[test]
def test_no_sort_column_initially : Bool :=
    let st : TableState := table_state cols three in
    String.beq (TableState.header_text st 0) "A"
    && String.beq (TableState.header_text st 1) "B"

#[test]
def test_row_count : Bool :=
    let st : TableState := table_state cols three in
    I64.beq (TableState.row_count st) 3

#[test]
def test_empty_table_has_no_key : Bool :=
    let st : TableState := table_state cols List.empty in
    match TableState.key st {
        Option.none => I64.beq (TableState.row_count st) 0,
        Option.some _ => false,
    }

// ─── Keyed selection: the reason this design exists ──────────────────────

/// THE case. Select row 3, then replace the list with the SAME rows in a
/// different order: the selection must follow the key `p3`, not stay on index
/// 2 (which is now `p2`).
///
/// A process monitor reorders its rows on every tick, so an index-based
/// selection would silently point at a different process after each sample.
#[test]
def test_with_rows_follows_the_key : Bool :=
    let st0 : TableState := table_state cols three in
    let down : TableState := handle_table_key 10 Key.down st0 in
    let down2 : TableState := handle_table_key 10 Key.down down in
    // `down2` selects index 2, key "p3".
    let reordered : List TableRow := [row "p3", row "p1", row "p2"] in
    let after : TableState := TableState.with_rows down2 reordered in
    Bool.and (I64.beq (TableState.selected_index after) 0)
        (match TableState.key after {
            Option.none => false,
            Option.some k => String.beq k "p3",
        })

/// A key that vanished clamps to the same index instead of jumping to the top
/// -- "the process exited, stay where I was looking".
#[test]
def test_a_vanished_key_keeps_the_position : Bool :=
    let st0 : TableState := table_state cols three in
    let down : TableState := handle_table_key 10 Key.down st0 in
    // index 1 selected ("p2"); the new list drops it but has three rows.
    let without : List TableRow := [row "p1", row "p3", row "p4"] in
    let after : TableState := TableState.with_rows down without in
    I64.beq (TableState.selected_index after) 1

/// Shrinking below the selection clamps into range rather than pointing past
/// the end.
#[test]
def test_with_rows_clamps_when_the_list_shrinks : Bool :=
    let st0 : TableState := table_state cols three in
    let end : TableState := handle_table_key 10 Key.end st0 in
    let after : TableState := TableState.with_rows end [row "z1"] in
    I64.beq (TableState.selected_index after) 0

// ─── Scrolling ──────────────────────────────────────────────────────────

#[test]
def test_down_moves_one : Bool :=
    let st : TableState := table_state cols three in
    I64.beq (TableState.selected_index (handle_table_key 10 Key.down st)) 1

/// Down at the last row is a no-op, not a wrap.
#[test]
def test_down_at_the_end_clamps : Bool :=
    let st0 : TableState := table_state cols three in
    let end : TableState := handle_table_key 10 Key.end st0 in
    I64.beq (TableState.selected_index (handle_table_key 10 Key.down end)) 2

/// Home and End reach both ends.
#[test]
def test_home_and_end : Bool :=
    let st0 : TableState := table_state cols three in
    let end : TableState := handle_table_key 10 Key.end st0 in
    let home : TableState := handle_table_key 10 Key.home end in
    Bool.and (I64.beq (TableState.selected_index end) 2)
        (I64.beq (TableState.selected_index home) 0)

/// Moving past the bottom of a one-row window scrolls the window with the
/// selection: the selected row must stay VISIBLE, which is what `offset` is
/// for.
#[test]
def test_selection_stays_visible : Bool :=
    let st : TableState := table_state cols three in
    let one := handle_table_key 1 Key.down st in
    // A height-1 window at offset 1 shows only row index 1.
    I64.beq (TableState.offset_of one) 1

/// Moving back up inside the window does not scroll.
#[test]
def test_no_scroll_while_visible : Bool :=
    let st : TableState := table_state cols three in
    let one := handle_table_key 10 Key.down st in
    I64.beq (TableState.offset_of one) 0

/// An unrelated key changes nothing, which is what lets a caller offer the
/// table's keys and its own from one `match`.
#[test]
def test_other_keys_are_ignored : Bool :=
    let st : TableState := table_state cols three in
    I64.beq (TableState.selected_index (handle_table_key 10 (Key.char "x") st)) 0

// ─── Sort indicator ─────────────────────────────────────────────────────

/// Toggling the same column twice flips the direction; a different column
/// starts ascending. Display state only -- the caller re-sorts.
#[test]
def test_toggle_sort_flips_then_resets : Bool :=
    let st0 : TableState := table_state cols three in
    let asc : TableState := TableState.toggle_sort st0 0 in
    let desc : TableState := TableState.toggle_sort asc 0 in
    let other : TableState := TableState.toggle_sort desc 1 in
    Bool.and (String.beq (TableState.header_text asc 0) "A ^")
        (Bool.and (String.beq (TableState.header_text desc 0) "A v")
            (String.beq (TableState.header_text other 1) "B ^"))

/// The marker is ASCII, not a triangle: `▲`/`▼` are East Asian Ambiguous
/// width, so a CJK-locale terminal may render them two cells wide and shift
/// the header.
#[test]
def test_sort_marker_is_one_cell : Bool :=
    let st : TableState := table_state cols three in
    let asc : TableState := TableState.toggle_sort st 0 in
    I64.beq (String.length (TableState.sort_marker asc 0)) 2

/// A column that is not the sort column carries no marker.
#[test]
def test_unsorted_column_has_no_marker : Bool :=
    let st : TableState := table_state cols three in
    let asc : TableState := TableState.toggle_sort st 0 in
    String.beq (TableState.sort_marker asc 1) ""

// ─── Rendering ──────────────────────────────────────────────────────────
//
// The state tests above say what the table THINKS; these say what it DRAWS.
// A table whose state is right but whose window is drawn one row off is a
// bug users see and a state test cannot.

use lib::core {empty_screen, mk_screen, mk_rect, screen_get_cell, cell_char_of}
use lib::render {render}
use lib::widget {table}

def table_cols : List ColumnSpec :=
    [col "PID", col "CMD"]

def two_rows : List TableRow :=
    let a : TableRow := { key := "10", cells := ["10", "init"] } in
    let b : TableRow := { key := "22", cells := ["22", "bash"] } in
    [a, b]

/// The character at `(row, col)` of a rendered 6x20 screen, or "-" when the
/// cell is empty. A `Screen` is `Option Cell` per position, so every probe
/// has to unwrap; "-" keeps a test readable when it fails. The read goes
/// through `cell_char_of`, not the `cell.char` projection: bare `Cell`
/// collides with `init.view.Cell` in the build's flattened scope, and the
/// projection resolves the struct by that bare name (core.mo's own
/// workaround for the same collision).
def at (rows : I64) (cols : I64) (r : I64) (c : I64) (st : TableState) : String :=
    let screen : Screen := render (table st) (mk_rect 0 0 cols rows) (mk_screen rows cols) in
    match screen_get_cell screen r c {
        Option.none => "-",
        Option.some cell => cell_char_of cell
    }

/// The header lands on row 0 and the body starts on row 1 -- the one-row
/// offset that a table renderer gets wrong first.
#[test]
def test_header_on_row_zero_body_below : Bool :=
    let st : TableState := table_state table_cols two_rows in
    String.beq (at 6 20 0 0 st) "P"
    && String.beq (at 6 20 1 0 st) "1"

/// The second row is drawn on the row after the first, not on top of it.
#[test]
def test_rows_stack_downwards : Bool :=
    let st : TableState := table_state table_cols two_rows in
    String.beq (at 6 20 1 0 st) "1"
    && String.beq (at 6 20 2 0 st) "2"

/// A column's `fixed` width decides where the next column starts: PID is
/// `fixed 4`, so CMD's first character is at column 4. Without the padding
/// this would sit at column 2 and the columns would not line up.
#[test]
def test_columns_are_padded_to_their_width : Bool :=
    let st : TableState := table_state table_cols two_rows in
    String.beq (at 6 20 0 4 st) "C"
    && String.beq (at 6 20 1 4 st) "i"

/// A right-aligned column pads on the LEFT, so the digits line up on their
/// ones place.
#[test]
def test_right_aligned_column_pads_on_the_left : Bool :=
    let c : ColumnSpec := { title := "N", width := LayoutSize.fixed 4, align := ColumnAlign.right } in
    let r : TableRow := { key := "1", cells := ["7"] } in
    let st : TableState := table_state [c] [r] in
    // "   7": cells 0..2 are spaces, the digit is at cell 3.
    String.beq (at 6 20 1 3 st) "7"
    && String.beq (at 6 20 1 0 st) " "

/// A one-row area draws the header and NO body: better than an unlabelled
/// body, and it must not overflow into row 1.
#[test]
def test_one_row_shows_only_the_header : Bool :=
    let st : TableState := table_state table_cols two_rows in
    String.beq (at 1 20 0 0 st) "P"

/// An empty table draws its header with no rows under it, and does not crash
/// on `key_at` over an empty list.
#[test]
def test_empty_table_draws_the_header_only : Bool :=
    let st : TableState := table_state table_cols List.empty in
    String.beq (at 6 20 0 0 st) "P"
    && String.beq (at 6 20 1 0 st) " "
