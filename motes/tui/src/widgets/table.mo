// Terminal UI Library - Table state (the widget `mon`'s process list needs)
//
// A scrolling, columned table: a header row of column titles, body rows of
// pre-formatted cells, a selected row, a visible window and a sort indicator.
//
// WHAT THIS OWNS, AND WHAT IT DOES NOT. The table owns the *view state* --
// which rows are visible, which is selected, which column is marked as the
// sort column and in which direction. It does NOT sort: only the caller knows
// that a pid column orders numerically while a command column orders
// lexically, and the cells here are already-formatted text. So `sort_col` and
// `sort_asc` are display state (the header indicator), and the caller reads
// them to pick its own comparator and hands back a sorted `rows` list. That
// seam is deliberate: a table that guessed at comparison would be wrong for
// every column it did not know.
//
// SELECTION IS KEYED, NOT INDEXED. `selected` is an index, but it is derived
// from `selected_key` every time the row list is replaced (`TableState.with_rows`).
// Rows reorder on every tick of a process monitor -- CPU% changes, sorts flip
// -- and an index-based selection would silently jump to whatever process
// happened to land on row 7. Following the key is what makes "I selected
// `postgres`, then `postgres` rose two rows" keep pointing at `postgres`. If
// the key is gone (the process exited) the index is clamped, which is the
// honest fallback.
//
// The state module imports nothing from widget.mo, keeping the dependency
// one-directional (widget.mo -> widgets/table.mo) exactly as widgets/list.mo
// and widgets/input.mo do.

use lib::types {Key, LayoutSize}
use lib::core {clamp}

/// How a column's cells line up. A right-aligned column is what puts a digit
/// count's ones in one place; `mon`'s numeric columns all want it.
pub type ColumnAlign {
    left,
    right
}

/// One column: what the header says, how wide it is, and how its cells align.
///
/// `width` is a `LayoutSize`, so a column can be `fixed 8` (a pid) or
/// `fill 1` (a command line that takes the rest of the row). The widths of all
/// columns are handed to `layout_row`, which is the same divider `Widget.row`
/// uses, so a table's columns and a hand-built row cannot drift apart.
pub struct ColumnSpec {
    title : String,
    width : LayoutSize,
    align : ColumnAlign
}

/// One body row. `key` is the STABLE identity the selection follows -- a pid
/// rendered as text in `mon`, any unique string in general. `cells` is one
/// pre-formatted string per column; the caller owns formatting (units,
/// padding, percentages), the table owns placement.
pub struct TableRow {
    key : String,
    cells : List String
}

/// The table's view state.
/// `Copy` for all three, and it is load-bearing rather than decorative: a
/// state machine's every operation reads the incoming state and builds a new
/// one, which is two uses of one binder. `mon`'s `Model` carries the same
/// instance for the same reason, and so does `llvm/src/ir.mo`'s `LLVMValue`.
/// All three records are immutable -- duplicating one aliases the same tree --
/// so nothing can be mutated through a duplicate.
/// A concrete `Copy` for the row list. There is no generic `Copy (List A)`
/// instance (it would have to require `Copy A` all the way down), and this
/// module genuinely needs one: `table_state` and `with_rows` both read their
/// `rows` parameter more than once -- once to find the selected key, once to
/// measure the list, once to store it. A duplicate aliases the SAME list, so
/// this licenses sharing without copying anything.
///
/// `std/src/ansi.mo`'s `pub instance Copy (Option Color)` is the precedent for
/// a concrete instance over a concrete container.
pub instance Copy (List TableRow) {
    def copy (xs : List TableRow) : Pair (List TableRow) (List TableRow) := Pair.pair xs xs
}

/// Likewise for the `Option I64` that carries a found index. A `List.get` and
/// the branch that matches on it are two reads of one binder.
pub instance Copy (Option I64) {
    def copy (o : Option I64) : Pair (Option I64) (Option I64) := Pair.pair o o
}

/// Ditto for the selection key, which `with_rows` reads to decide whether the
/// old key survived.
pub instance Copy (Option String) {
    def copy (o : Option String) : Pair (Option String) (Option String) := Pair.pair o o
}

pub instance Copy ColumnSpec {
    def copy (c : ColumnSpec) : Pair ColumnSpec ColumnSpec := Pair.pair c c
}

pub instance Copy TableRow {
    def copy (r : TableRow) : Pair TableRow TableRow := Pair.pair r r
}

pub struct TableState {
    columns : List ColumnSpec,
    rows : List TableRow,
    /// The index of the selected row. Kept in step with `selected_key` by
    /// `TableState.with_rows` and `handle_table_key`; never set directly.
    selected : I64,
    /// The key of the selected row, which is what survives a row replacement.
    selected_key : Option String,
    /// The index of the first visible body row.
    offset : I64,
    /// The column marked as the sort column, or -1 for none. Display only --
    /// see this file's header.
    sort_col : I64,
    /// Whether the marked sort column is ascending.
    sort_asc : Bool
}

pub instance Copy TableState {
    def copy (st : TableState) : Pair TableState TableState := Pair.pair st st
}

/// A table over `rows` with the first row selected, window at the top, no
/// sort column marked.
pub def table_state (columns : List ColumnSpec) (rows : List TableRow) : TableState :=
    let st : TableState := {
        columns := columns,
        rows := rows,
        selected := 0,
        selected_key := first_key rows,
        offset := 0,
        sort_col := 0 - 1,
        sort_asc := true
    } in
    st

def first_key (rows : List TableRow) : Option String :=
    match rows {
        List.empty => Option.none,
        List.cons r _ => Option.some r.key
    }

/// The number of rows. A caller sizing a scrollbar wants this rather than a
/// second `List.length` over its own copy.
pub def TableState.row_count (st : TableState) : I64 :=
    List.length st.rows

/// The selected row's key, if any.
pub def TableState.key (st : TableState) : Option String := st.selected_key

/// The selected row, if the key is still present.
pub def TableState.selected_row (st : TableState) : Option TableRow :=
    List.get st.selected st.rows

// ─── Replacing the rows ─────────────────────────────────────────────────

/// Replace the row list, RE-SELECTING BY KEY.
///
/// This is the operation the whole keyed-selection design exists for. The new
/// list is very likely a reordering of the old one; the old index means
/// nothing against it, so the selection is re-derived from
/// `selected_key`. A key that has vanished clamps to the same index, which is
/// the "the process exited, stay where I was looking" behaviour a monitor
/// wants.
pub def TableState.with_rows (st : TableState) (rows : List TableRow) : TableState :=
    // Three reads of `rows` (find the key, measure the list, store it) plus
    // two of `found`. `Copy (List TableRow)` and `Copy (Option I64)` -- both
    // declared above -- are what license that: a duplicate aliases the same
    // list, so nothing here allocates.
    let found : Option I64 := index_of_key st.selected_key rows in
    let idx : I64 :=
        match found {
            Option.some i => i,
            Option.none => clamp st.selected 0 (I64.sub (List.length rows) 1)
        } in
    let next_key : Option String :=
        match found {
            Option.some _ => st.selected_key,
            Option.none => key_at idx rows
        } in
    { st with
        rows := rows,
        selected := idx,
        selected_key := next_key
    }

/// The index of the row whose key is `key`, or `none`.
#[terminating]
def index_of_key (key : Option String) (rows : List TableRow) : Option I64 :=
    match key {
        Option.none => Option.none,
        Option.some want => index_of_key_go want rows 0
    }

/// Walk for `want`, answering the first match. A linear scan is right here:
/// the list is at most a few thousand rows and this runs once per sample, not
/// once per keypress.
#[terminating]
def index_of_key_go (want : String) (rows : List TableRow) (i : I64) : Option I64 :=
    match rows {
        List.empty => Option.none,
        List.cons r rest =>
            // `r.key` is read once: a second read of the same affine binding
            // through a match binder is the `over_use` shape.
            let k : String := r.key in
            if String.beq k want
            then Option.some i
            else index_of_key_go want rest (I64.add i 1)
    }

/// The key at row `i`, or `none` when the index is out of range.
def key_at (i : I64) (rows : List TableRow) : Option String :=
    match List.get i rows {
        Option.none => Option.none,
        // Annotated: a match binder's type is still a metavariable when the
        // affine walk runs, so `r.key` needs the declared type in hand.
        Option.some r =>
            let row : TableRow := r in
            Option.some row.key
    }

// ─── Keys ───────────────────────────────────────────────────────────────

/// The window height a keypress is resolved against. The table does not know
/// its own height -- the widget tree sizes it -- so, like `handle_list_key`,
/// the caller passes it. `height` counts BODY rows: the header is the
/// caller's business and `render_table` subtracts it.
pub def TableState.table_height (rows : I64) : I64 := rows

/// The last body row index a `height`-tall window shows from `offset`.
def window_end (offset : I64) (height : I64) (count : I64) : I64 :=
    clamp (I64.sub (I64.add offset height) 1) 0 (I64.sub count 1)

/// Move the selection to `target` (already clamped), scrolling `offset` the
/// minimum needed to keep it inside a `height`-row window.
///
/// The `Bool.not (target < ...)` spelling is this mote's `>=`: `>=` has no
/// infix entry in the host lowering pass (core.mo's bounds checks say the
/// same).
def scroll_to (target : I64) (height : I64) (st : TableState) : TableState :=
    let offset : I64 :=
        if target < st.offset
        then target
        else if Bool.not (target < I64.add st.offset height)
        then I64.sub (I64.add target 1) height
        else st.offset in
    { st with selected := target, offset := offset, selected_key := key_at target st.rows }

/// Move the selection by `delta`, clamped to the table, keeping it visible.
/// No-op on an empty table.
def select (delta : I64) (height : I64) (st : TableState) : TableState :=
    let count : I64 := List.length st.rows in
    if count < 1
    then st
    else scroll_to (clamp (I64.add st.selected delta) 0 (I64.sub count 1)) height st

/// Mark column `col` as the sort column. The same column twice FLIPS the
/// direction (what every table UI does); a different column starts ascending.
///
/// Display state only: the caller reads `sort_col`/`sort_asc` and re-sorts its
/// own rows. See this file's header for why the table does not sort.
pub def TableState.toggle_sort (st : TableState) (col : I64) : TableState :=
    if I64.beq st.sort_col col
    then { st with sort_asc := Bool.not st.sort_asc }
    else { st with sort_col := col, sort_asc := true }

/// The marker the header draws beside the sort column: an upward or downward
/// triangle, or "" when the column is not the sort column.
///
/// ASCII `^`/`v` rather than `▲`/`▼` on purpose: the triangles are East Asian
/// Ambiguous width, so a terminal in a CJK locale may render either as one
/// cell or two, and a header that shifts by a column is a visible bug. `^`/`v`
/// are width 1 everywhere.
pub def TableState.sort_marker (st : TableState) (col : I64) : String :=
    if Bool.not (I64.beq st.sort_col col)
    then ""
    else if st.sort_asc
    then " ^"
    else " v"

/// One keypress's worth of state transition: `up`/`down` by one,
/// `page_up`/`page_down` by a window, `home`/`end` to the ends. Every other
/// key leaves the table alone, which is what lets a caller offer the table's
/// keys and its own from one `match`.
pub def handle_table_key (height : I64) (k : Key) (st : TableState) : TableState :=
    match k {
        Key.up => select (0 - 1) height st,
        Key.down => select 1 height st,
        Key.page_up => select (0 - height) height st,
        Key.page_down => select height height st,
        Key.home => scroll_to 0 height st,
        Key.end => scroll_to (I64.sub (List.length st.rows) 1) height st,
        _ => st
    }

// ─── Header text ────────────────────────────────────────────────────────

/// A column's header text: its title plus the sort marker. Split out because
/// the renderer and the tests both want it, and because building it inline
/// would put a `++` chain in the renderer's hot loop.
pub def TableState.header_text (st : TableState) (col : I64) : String :=
    match List.get col st.columns {
        Option.none => "",
        Option.some c =>
            // Bound: `c.title` is read once, and the marker is appended to a
            // local so the affine chain is one read per value.
            let title : String := c.title in
            String.concat title (TableState.sort_marker st col)
    }

/// A column's width as the layout engine wants it.
def width_of (c : ColumnSpec) : LayoutSize := c.width

/// A column's alignment.
pub def align_of (c : ColumnSpec) : ColumnAlign := c.align

/// A row's stable key.
pub def row_key (r : TableRow) : String := r.key

/// A row's cells, in column order.
pub def row_cells (r : TableRow) : List String := r.cells

// ─── Read-only accessors the renderer needs ─────────────────────────────
//
// `TableState` is a struct, so the RENDERER (a different module) cannot read
// its fields without these. Keeping them a short named list rather than a
// `#[derive Lens` sweep is deliberate: the renderer needs exactly four things
// -- the columns, the widths, where the window starts and which row is
// selected -- and every other field (`rows`, `selected_key`, the sort state)
// stays the state machine's own business.

/// The columns, for a caller that needs the alignments beside the widths.
pub def TableState.columns (st : TableState) : List ColumnSpec := st.columns

/// How many columns there are. A caller that wants the header strings asks for
/// this rather than a `List.length` over `columns`.
pub def TableState.column_count (st : TableState) : I64 := List.length st.columns

/// The index of the first visible body row.
pub def TableState.offset_of (st : TableState) : I64 := st.offset

/// The selected row's index.
pub def TableState.selected_index (st : TableState) : I64 := st.selected

/// The columns' widths as `LayoutSize`s, for `layout_row`.
///
/// Exported so the renderer hands `layout_row` the SAME list a `Widget.row`
/// would, which is what keeps a table's column boundaries and a hand-built
/// row's from drifting apart.
#[terminating]
pub def TableState.widths (st : TableState) : List LayoutSize :=
    map_widths st.columns

#[terminating]
def map_widths (cs : List ColumnSpec) : List LayoutSize :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.cons c.width (map_widths rest)
    }
