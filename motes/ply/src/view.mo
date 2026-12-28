// Ply's view: `EditorState -> Widget`, composed from tui's components
// (code-editor.md Phase 3).
//
// THE VIEW BUILDS NO NEW RENDERING MACHINERY. Every visual is an existing
// tui piece: `Widget.column` + `sized` split the screen into the text
// area and the status line, `Widget.row` splits each visible row into
// the gutter and the text, `label` paints the gutter, the `spans` leaf
// paints the styled text, and `Text.slice_spans` cuts a row's segments
// around a highlighted span. The view's own work is GEOMETRY (which
// lines are visible, where each selection lands on each row) and
// COMPOSITION (which style merges onto which segment) -- the same
// split `motes/weaver`'s rows/pane components draw.
//
// SELECTIONS ARE BACKGROUNDS, NOT REVERSE VIDEO: a selection merges a
// `bg` color into the covered cells' styles, so a selected keyword
// stays bold blue ON TOP of the selection background -- the two layers
// compose instead of one erasing the other. Only the PRIMARY HEAD is
// reverse video (the caret's unmissable block, the same visual tui's
// `text_input` cursor uses), and it merges the same way, onto whatever
// style the cell already carries.
//
// BYTE OFFSETS BECOME CELLS AT THIS EDGE AND NOWHERE ELSE (the plan's
// Decision 2): the document and its selections speak bytes, the screen
// speaks cells, and `Text.col_of_byte` is the one bridge. A selection
// covering half a multi-byte glyph snaps to the glyph's start cell --
// a selection never splits a character, the same rule `Text.snap_span`
// states for weaver's mouse selections.
//
// NO LOCAL IS NAMED `insert`/`select`/`prefix`/`tick`: whole-program
// constructor names that shadow same-named locals are the plan's named
// risk. The selections are therefore always spelled in full.
//
// NO `#[derive]` HERE: this file holds function bodies, and a
// derive-bearing file must hold none (`motes/tui/src/types.mo`'s rule).

use init::shared {Shared}
use lib::types {Rope, Selection, Selections, Mode}
use lib::rope {Rope.line_start, Rope.line_of, Rope.line_content_end,
    Rope.end_offset, Rope.newlines, Rope.slice}
use lib::selection {Selection.start, Selection.stop, Selections.primary_sel}
use lib::model {Document, Document.diagnostics_of, EditorState,
    EditorState.active_doc, EditorState.scroll_of, EditorState.rows_of,
    EditorState.cols_of, EditorState.status_of, EditorState.mode_of,
    EditorState.pending_of, EditorState.hscroll_of, EditorState.picker_files_of,
    EditorState.picker_query_of, EditorState.picker_selected_of}
use lib::picker {Picker.rank, Picker.window_offset, Picker.clamp_selected,
    Picker.take_from}
use lib::keymap {Keymap.mode_table, Keymap.continuations, Continuation}
use lib::lsp_client {LspCompletion, LspCompletion.label_of, LspCompletion.detail_of,
    LspCompletion.inserting_of, LspSession, LspSession.completions_of}
use lib::completion {completion_selected}
use lib::model {BufferEntry, BufferEntry.name_of, EditorState.buffer_entries}

use lib::picker {Picker.clamp_selected, Picker.window_offset, Picker.window_of, Browser.rank}

use lib::lsp_client {LspDiagnostic, LspDiagnostic.line_of, LspDiagnostic.start_of,
    LspDiagnostic.stop_of, LspDiagnostic.severity_of}
use tui::widgets::dialog {DialogModel, Dialog.body_rows, Dialog.content_width,
    Dialog.frame_height, Dialog.frame_width, Dialog.rows, Dialog.total_rows_rendered}
use lib::dialogs {confirm_dialog, hover_dialog, key_guide_dialog}
use lib::config {Config, Options, Options.gutter_of}

use lib::pane {panes_of, pane_at, pane_from_state, pane_selections, pane_scroll,
    pane_hscroll, split_single}
use lib::types {Pane, SplitTree}

// The mote's `Copy` instances, so `Pane`/`SplitTree` resolve as ones HERE too
// (`instances.mo` carries them; a file that uses a value twice must see them).
use lib::instances {}
use lib::highlight {Highlight.config_for, Highlight.config_from, Highlight.lex, Highlight.segments, LanguageConfig}
use tui::types {LayoutSize, TextStyle, TextSegment, Key, Rect}
use tui::layout {layout_row, layout_column}
use tui::core {style_default, style_merge, mk_text_segment, clamp}
use tui::widget {Widget, SizedWidget, BorderStyle, label, spans, sized, with_style,
    padding, border_titled}
use tui::text {Text.width, Text.col_of_byte, Text.slice_spans, Text.width_spans, Text.snap_span, Text.byte_at_col}
use std::ansi {Color}

// ── Geometry ───────────────────────────────────────────────────────────────

/// The status line's height: one row, always.
pub def View.status_height : I64 := 1

/// The gutter's width in cells: line numbers right-aligned in four
/// cells plus one separating space. Five admits files to 9999 lines
/// without the gutter growing mid-session; a larger file keeps the
/// last four digits, which is what every terminal editor does past
/// the fixed field anyway.
pub def View.gutter_width : I64 := 5

/// The text area's height: the terminal's rows less the status line.
/// A terminal too short for both answers 0, and the view paints no
/// rows -- `layout_column`'s clamping makes that safe rather than
/// something to defend against here.
pub def View.text_height (rows : I64) : I64 :=
    if rows < View.status_height + 1 then 0 else rows - View.status_height

/// The text area's width: the terminal's columns less the gutter.
pub def View.text_width (cols : I64) : I64 :=
    if cols < View.gutter_width + 1 then 0 else cols - View.gutter_width

/// The first visible line, from the stored scroll CLAMPED to keep the
/// primary head's line on screen: a head below the window pulls the
/// window down to it, a head above pulls it up. The stored value is
/// the baseline (a future scroll command sets it); the clamp is the
/// guarantee that the caret is never off-screen, which is the whole
/// reason the view computes this rather than trusting `scroll`.
pub def View.first_visible (st : EditorState) : I64 :=
    match EditorState.active_doc st {
        Option.some doc => ply_first_visible st doc,
        Option.none => EditorState.scroll_of st
    }

/// How many lines the window keeps between the caret and its own edge.
///
/// SCROLLOFF, and it is what makes a motion near the bottom of the screen readable:
/// with no margin the caret parks on the window's last row and the lines it is
/// moving INTO are below the fold, so you type blind until the caret passes the
/// edge. Two lines is enough to see the next and the one after, which is the reason
/// Vim's default is 0 and every configuration sets it.
///
/// IT IS SMALL ON PURPOSE. Each unit costs that many rows of usable screen, so a
/// large margin on a short terminal leaves almost no text -- hence the clamp below,
/// which refuses a margin taller than a third of the area.
pub def View.scrolloff : I64 := 2

/// `scrolloff` for a text area `height` rows tall: never more than a third of it,
/// so a short terminal keeps most of its rows for text.
pub def View.scrolloff_for (height : I64) : I64 :=
    let third : I64 := height / 3 in
    if View.scrolloff < third then View.scrolloff else third

/// The clamped first line for a known document. The head's line is
/// the anchor; the stored scroll is only a starting point.
///
/// THE CLAMP LEAVES A MARGIN (`View.scrolloff_for`), not merely one row: a caret
/// on the window's last row would put everything it is about to move into below the
/// fold. The two arms are the same rule from each side -- a head above the window
/// pulls it up so the head sits `margin` rows down, a head below pulls it so the
/// head sits `margin` rows up -- and the margin is subtracted from `height` so the
/// two can never disagree about how much room there is.
def ply_first_visible (st : EditorState) (doc : Document) : I64 :=
    ply_first_visible_from st doc (EditorState.scroll_of st)

/// The clamp over an EXPLICIT stored window line.
///
/// THE STORED LINE IS A PARAMETER SO A PANE CAN PASS ITS OWN. A split's panes each
/// have a window (`Pane.scroll`), and the focused one's is the state's because the
/// caret bridge keeps them equal -- but a pane looking at ANOTHER part of the same
/// buffer must be drawn from its own value, not the focused pane's. The head still
/// anchors the clamp in both cases: a pane scrolled away from its own caret is
/// pulled back, which is the rule the unsplit editor has always had.
pub def ply_first_visible_from (st : EditorState) (doc : Document) (stored : I64) : I64 :=
    let height : I64 := View.text_height (EditorState.rows_of st) in
    if height < 1
    then 0
    else
        let rope : Rope := ply_doc_rope doc in
        let head_line : I64 := Rope.line_of rope (ply_primary_head st) in
        let margin : I64 := View.scrolloff_for height in
        if head_line < stored + margin
        then ply_above_margin head_line margin
        else if stored + height < head_line + margin + 1
        then ply_below_margin head_line height margin
        else stored

/// The window's first line when the head is too near its top: pull the window up
/// until the head sits `margin` rows down. Never negative.
pub def ply_above_margin (head_line : I64) (margin : I64) : I64 :=
    let wanted : I64 := head_line - margin in
    if wanted < 0 then 0 else wanted

/// The window's first line when the head is too near its bottom: pull it down until
/// the head sits `margin` rows up from the last visible row.
pub def ply_below_margin (head_line : I64) (height : I64) (margin : I64) : I64 :=
    let wanted : I64 := head_line - height + margin + 1 in
    if wanted < 0 then 0 else wanted

/// The first visible COLUMN of the text area -- the horizontal half of
/// `View.first_visible`, and the same shape: `hscroll` is the baseline and
/// the clamp is the guarantee that the caret is never painted past the
/// right margin.
///
/// THIS IS THE WHOLE OF HORIZONTAL SCROLLING. A line is not wrapped (that
/// is a later change, and it reflows rows besides), so a line longer than
/// the text area is CLIPPED at the margin. Without a window the caret
/// simply stops being painted once its column passes `text_width` -- the
/// head is real and the status line counts it, but the terminal shows no
/// caret at all. Moving the window instead is the fix.
///
/// The two clamps mirror the vertical pair exactly (a head left of the
/// window pulls it left, one right of it pulls it right, otherwise the
/// stored value holds), so the behaviour a reader already knows from
/// scrolling lines applies unchanged to columns.
///
/// A text area of width 0 has no cell to show, so the answer is the stored
/// value clamped at 0 -- never a negative column.
pub def View.left_col (st : EditorState) : I64 :=
    match EditorState.active_doc st {
        Option.some doc => ply_left_col st doc,
        Option.none => ply_non_negative (EditorState.hscroll_of st)
    }

/// The clamped first column for a known document.
def ply_left_col (st : EditorState) (doc : Document) : I64 :=
    ply_left_col_from st doc (EditorState.hscroll_of st)

/// The horizontal clamp over an EXPLICIT stored column -- `ply_first_visible_from`'s
/// twin, and a parameter for the same reason: each pane of a split has its own.
pub def ply_left_col_from (st : EditorState) (doc : Document) (stored_col : I64) : I64 :=
    let width : I64 := View.text_width (EditorState.cols_of st) in
    let stored : I64 := ply_non_negative stored_col in
    if width < 1
    then stored
    else
        let caret : I64 := ply_caret_col st doc in
        if caret < stored
        then caret
        else if Bool.not (caret < stored + width)
        then caret - width + 1
        else stored

/// The primary head's display COLUMN on its own line -- the coordinate the
/// horizontal clamp is stated in. Bytes become cells here, the same
/// `Text.col_of_byte` bridge every other geometry in this file uses.
def ply_caret_col (st : EditorState) (doc : Document) : I64 :=
    let rope : Rope := ply_doc_rope doc in
    let head : I64 := ply_primary_head st in
    let line : I64 := Rope.line_of rope head in
    let ls : I64 := Rope.line_start rope line in
    let text : String := Rope.slice rope ls (Rope.line_content_end rope line - ls) in
    Text.col_of_byte text (head - ls)

/// A column never goes below 0: a stored `hscroll` of -5 and a head at 0
/// both mean "the window starts at the first cell".
def ply_non_negative (n : I64) : I64 := if n < 0 then 0 else n

/// The horizontal window for a row's segments: `(lo, hi)` in cells. `lo` is
/// floored to a character boundary so a wide glyph straddling the left edge
/// is shown whole rather than cut in half (the rule `Text.drop_cols`
/// states); `hi` is one text area past it.
def ply_window (text : String) (left : I64) (width : I64) : Pair I64 I64 :=
    let lo : I64 := ply_snap_left text left in
    let hi : I64 := left + width in
    Pair.pair lo (if lo < hi then hi else lo)

/// The left edge floored to the glyph start it lands in: `Text.snap_span`
/// floors a column to a glyph start, which is exactly the question here.
def ply_snap_left (text : String) (left : I64) : I64 :=
    if left < 1
    then 0
    else
        match Text.snap_span text left left {
            Pair.pair lo _ => ply_non_negative lo
        }

/// The document's rope, read once.
def ply_doc_rope (doc : Document) : Rope :=
    match doc { { rope, .. } => rope }

/// The document's selections, read once.
/// The document's language name, read once.
def ply_doc_lang (doc : Document) : String :=
    match doc { { language, .. } => language }

/// The primary head offset, or 0 when there is no primary selection
/// (the editor always has one; the 0 keeps the geometry total).
def ply_primary_head (st : EditorState) : I64 :=
    // THE CARET IS THE STATE'S (Phase 8): a document no longer carries one, so
    // this takes the view state rather than the document it used to read.
    match Selections.primary_sel (EditorState.selections_of st) {
        Option.some s => s.head,
        Option.none => 0
    }

// ── Rows: the text area's content ──────────────────────────────────────────

/// One visible row's worth of data: the line's number, its content
/// (no terminator), and the document-relative byte offsets the content
/// spans. The view computes this once per row and both the gutter and
/// the text paint from it.
pub struct RowView {
    /// The line's index (0-based), for the gutter.
    line : I64,
    /// The line's content, terminator excluded.
    text : String,
    /// The content's first byte, document-relative.
    start : I64,
    /// One past the content's last byte, document-relative.
    stop : I64
}

/// `RowView` is a small immutable record of `I64`s and a `String`, read
/// several times per row (the selection cut reads `start` and `text`,
/// the caret cut reads them again) -- the same shape and the same
/// reasoning as `Copy Rope` (`rope.mo`) and `Copy EditorState`
/// (`model.mo`): a duplicate of the VALUE is the correct duplicate, and
/// the instance licenses the reads instead of a `Shared` share at each
/// one.
pub instance Copy RowView {
    def copy (r : RowView) : Pair RowView RowView :=
        match r {
            { line, text, start, stop } =>
                let one : RowView := { line := line, text := text, start := start, stop := stop } in
                let two : RowView := { line := line, text := text, start := start, stop := stop } in
                Pair.pair one two
        }
}

/// The row's line index, read once -- the accessor shape `model.mo`'s
/// `*_of` defs set, so a consumer never needs a record pattern.
pub def RowView.line_of (r : RowView) : I64 :=
    match r { { line, .. } => line }

/// The row's text, read once.
pub def RowView.text_of (r : RowView) : String :=
    match r { { text, .. } => text }

/// The row's first byte, read once.
pub def RowView.start_of (r : RowView) : I64 :=
    match r { { start, .. } => start }

/// One past the row's last byte, read once.
pub def RowView.stop_of (r : RowView) : I64 :=
    match r { { stop, .. } => stop }

/// The rows `height` tall starting at `first`: the visible window of
/// the document. A window reaching past the last line answers fewer
/// rows, and the renderer paints the unused area rows as background --
/// an `empty_screen` starts blank.
#[partial]
pub def View.rows (doc : Document) (first : I64) (height : I64) : List RowView :=
    ply_rows_go doc first height List.empty

#[partial]
def ply_rows_go (doc : Document) (line : I64) (left : I64) (acc : List RowView)
    : List RowView :=
    if left < 1
    then List.reverse acc
    else
        let doc2 := doc in
        if Bool.not (ply_line_exists doc2 line)
        then List.reverse acc
        else
            let row : RowView := ply_row_of doc2 line in
            ply_rows_go doc2 (line + 1) (left - 1) (List.cons row acc)

/// Does line `line` exist? A rope with N newlines has lines `0..N`
/// (the newline COUNT is the line index of the last line), so the test
/// is one comparison against the cached total -- no walk.
def ply_line_exists (doc : Document) (line : I64) : Bool :=
    Bool.and (Bool.not (line < 0)) (line < Rope.newlines (ply_doc_rope doc) + 1)

/// One row's data for an existing line.
def ply_row_of (doc : Document) (line : I64) : RowView :=
    let rope : Rope := ply_doc_rope doc in
    let start : I64 := Rope.line_start rope line in
    let stop : I64 := Rope.line_content_end rope line in
    { line := line,
        text := Rope.slice rope start (stop - start),
        start := start,
        stop := stop }

// ── The styled text of one row ─────────────────────────────────────────────

/// The row's segments: the highlighter's base layer, with every
/// selection's background merged onto the covered cells and the
/// primary head's cell reversed.
///
/// THE ORDER IS THE LAYERING: highlight first (the palette), selection
/// backgrounds second (they merge INTO the palette, so a selected
/// keyword keeps its blue foreground under the selection bg), the
/// primary head last (it merges onto whatever the cell already
/// carries, palette or palette+selection).
/// `doc`'s row painted with the caret a VIEW holds.
///
/// THE SELECTIONS ARE AN ARGUMENT, not a field: Phase 8 moved the caret onto the
/// editor state (one per open buffer), because a document shown twice has two.
/// Every caller here has them already -- `View.rows` is handed them by the
/// widget layer.
pub def View.row_segments (cfg : LanguageConfig) (doc : Document) (sel : Selections)
    (row : RowView) : List TextSegment :=
    let doc2 := doc in
    let sel2 := sel in
    let base : List TextSegment :=
        Highlight.segments (Highlight.lex cfg row.text) row.text in
    let selected : List TextSegment :=
        ply_merge_selections sel2 row base in
    // THE ROW'S OWN DIAGNOSTICS, FILTERED ONCE, then used by BOTH layers -- the
    // underlines here and the gutter mark in `ply_row_widget`. Filtering once
    // serves two reads, which is why the bucket is built in this def rather than
    // in each caller.
    let mine : List LspDiagnostic := ply_row_diags (Document.diagnostics_of doc2) row in
    // THE DIAGNOSTICS RUN BETWEEN THE SELECTIONS AND THE CARET. A squiggle
    // annotates the text; the caret is the thing the next keystroke acts on, so
    // it must not be hidden under one -- and a selection's background has to stay
    // visible for the same reason. Three layers, each composing onto the one
    // before it: palette, then backgrounds, then underlines, then the caret.
    let under : List TextSegment :=
        ply_merge_diagnostics mine row selected in
    ply_reverse_primary_head sel2 row under

/// The worst severity among the diagnostics placed on this row, or 0 for a
/// row with none -- what the gutter mark shows.
///
/// THE WORST, NOT THE FIRST: a row with a warning and an error must mark as an
/// error, or the gutter would understate the file. LSP numbers run 1 (error) to
/// 4 (hint), so "worst" is the SMALLEST non-zero number, and an unknown severity
/// (0) never wins over a known one.
///
/// A ROW IS CHOSEN BY BYTES, not by the diagnostic's own `line` field: an
/// unplaceable diagnostic keeps its line but gets a zero span (the client's
/// documented behaviour), and that line is still the row worth marking.
///
/// IT TAKES THE ROW'S OWN DIAGNOSTICS (`ply_row_diags`), not the document's whole
/// list. Walking the whole list per row was O(rows x diagnostics) of pure integer
/// work on every frame; the filter happens once per row instead, and this def then
/// sees only what it can use.
#[terminating]
def ply_row_severity (ds : List LspDiagnostic) (row : RowView) : I64 :=
    match ds {
        List.empty => 0,
        List.cons one rest =>
            let shared := one in
            let here : I64 :=
                if ply_on_row shared row
                then LspDiagnostic.severity_of shared
                else 0 in
            let worst : I64 := ply_row_severity rest row in
            ply_worse_severity here worst
    }

/// The diagnostics that NAME this row, filtered out of the document's whole list
/// in ONE pass.
///
/// THIS IS THE BUCKET, and it is what makes the diagnostics layer linear in the
/// rows rather than in `rows x diagnostics`. Before it, both the gutter mark and
/// the underline walk started from the document's entire list for EVERY visible
/// row: a hundred diagnostics on a fifty-row screen was five thousand `ply_on_row`
/// calls per frame, and -- far worse -- every one that hit then recomputed
/// `Text.width` and `Text.col_of_byte` on the row's text, each of which builds a
/// `Glyph` per character. The filter is integer comparisons only, so paying it
/// once per row is cheap; the glyph work that follows then happens once per
/// diagnostic that can actually paint, which is what it should always have been.
///
/// ORDER IS PRESERVED. Two diagnostics on one row underline in the order the
/// server published them, which is the order the tests assert.
#[terminating]
def ply_row_diags (ds : List LspDiagnostic) (row : RowView) : List LspDiagnostic :=
    match ds {
        List.empty => List.empty,
        List.cons one rest =>
            if ply_on_row one row
            then List.cons one (ply_row_diags rest row)
            else ply_row_diags rest row
    }

/// Whether `d` names `row`: its line is the row's 1-based number, or its placed
/// span intersects the row's bytes. Both tests are needed -- a diagnostic the
/// client could not place has a zero span and only its line to go on.
def ply_on_row (d : LspDiagnostic) (row : RowView) : Bool :=
    let shared := d in
    let line : I64 := LspDiagnostic.line_of shared in
    let lo : I64 := LspDiagnostic.start_of shared in
    let hi : I64 := LspDiagnostic.stop_of shared in
    if I64.beq line (row.line + 1)
    then true
    else Bool.and (lo < row.stop + 1) (Bool.not (hi < row.start))

/// The worse of two severities, treating 0 as "none" (never worse than a real
/// one). Lower is worse in LSP's numbering.
def ply_worse_severity (a : I64) (b : I64) : I64 :=
    if I64.beq a 0 then b
    else if I64.beq b 0 then a
    else if I64.lt a b then a
    else b

/// Merge every diagnostic's underline onto the row's segments. Runs BETWEEN the
/// selections and the caret, so the caret stays topmost -- the layering this
/// file's header states for selections, extended by one layer.
///
/// AN EMPTY LIST IS THE IDENTITY, which is the common case: `Document` starts
/// with no diagnostics and a buffer the server has not spoken about keeps none,
/// so the ordinary repaint pays one `match` and nothing else.
///
/// THE ROW'S CELL WIDTH IS COMPUTED ONCE, HERE, and threaded down. It used to be
/// computed inside `ply_merge_underline` -- once per diagnostic that hit the row --
/// and `Text.width` decomposes the text into a `Glyph` per character. Ten
/// diagnostics on one long row were ten full decompositions per frame; now it is
/// one.
def ply_merge_diagnostics (ds : List LspDiagnostic) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    ply_merge_diags_go ds row (Text.width row.text) segs

#[terminating]
def ply_merge_diags_go (ds : List LspDiagnostic) (row : RowView) (total : I64)
    (segs : List TextSegment) : List TextSegment :=
    match ds {
        List.empty => segs,
        List.cons one rest =>
            let next : List TextSegment := ply_merge_underline segs one row total in
            ply_merge_diags_go rest row total next
    }

/// One diagnostic's underline, cut and merged onto the row. A diagnostic that
/// does not touch this row is the identity on the segments.
def ply_merge_underline (segs : List TextSegment) (d : LspDiagnostic) (row : RowView)
    (total : I64) : List TextSegment :=
    let shared_d := d in
    let lo : I64 := LspDiagnostic.start_of shared_d in
    let hi : I64 := LspDiagnostic.stop_of shared_d in
    if Bool.not (ply_span_hits lo hi row)
    then segs
    else
        let c0 : I64 := clamp (Text.col_of_byte row.text (lo - row.start)) 0 total in
        let c1 : I64 := clamp (Text.col_of_byte row.text (hi - row.start)) 0 total in
        // A ZERO-WIDTH SPAN UNDERLINES ONE CELL rather than nothing: an
        // unplaceable diagnostic keeps a zero span (the client's rule), and a
        // squiggle that paints no cell is invisible. This is the same widening
        // `toolkit::position` applies to a zero-width wire range.
        let wide : I64 := if I64.lt c0 c1 then c1 else c0 + 1 in
        if Bool.not (c0 < wide)
        then segs
        else
            let shared := segs in
            let head : List TextSegment := Text.slice_spans shared 0 c0 in
            let mid : List TextSegment := ply_map_underline (Text.slice_spans shared c0 wide) in
            let tail : List TextSegment :=
                Text.slice_spans shared wide (Text.width_spans shared) in
            ply_join3 head mid tail

/// Whether a diagnostic's byte span `[lo, hi)` intersects the row's
/// `[start, stop)` -- the same overlap test `ply_merge_one` applies to a
/// selection, so one rule decides "does this layer touch this row" for both.
///
/// A ZERO-WIDTH SPAN STILL NAMES ITS STARTING ROW rather than none: an
/// unplaceable diagnostic keeps a zero span (the client's rule), and a row that
/// carries an error should be marked even when the server's range did not map.
def ply_span_hits (lo : I64) (hi : I64) (row : RowView) : Bool :=
    if I64.beq lo hi
    then Bool.and (row.start < lo + 1) (Bool.not (row.stop < lo))
    else Bool.and (lo < row.stop) (row.start < hi)

/// Merge the underline onto a covered segment, keeping everything the cell
/// already carries.
#[partial]
def ply_map_underline (segs : List TextSegment) : List TextSegment :=
    match segs {
        List.empty => List.empty,
        List.cons one rest =>
            List.cons (mk_text_segment one.text (style_merge View.underline_style one.style))
                (ply_map_underline rest)
    }

/// Merge every selection's background onto the row's segments. A
/// selection may cover any part of any row; the ones that touch THIS
/// row contribute a bg-styled span, the others contribute nothing.
#[partial]
def ply_merge_selections (sel : Selections) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    match sel {
        { ranges, .. } => ply_merge_ranges ranges row segs
    }

/// Fold the ranges over the segments: each range that intersects the
/// row re-styles the covered cells, in range order. Later ranges see
/// the earlier ranges' work, which is correct -- two selections on
/// one row are disjoint by construction (the transaction's overlap
/// check), so at most one range styles any cell.
#[partial]
def ply_merge_ranges (ranges : List Selection) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    match ranges {
        List.empty => segs,
        List.cons one rest =>
            ply_merge_ranges rest row (ply_merge_one one row segs)
    }

/// One selection's contribution to one row. The selection's byte span
/// `[lo, hi)` intersects the row's `[start, stop)` -- or it does not,
/// and the row keeps its styles. A BARE CURSOR (`lo == hi`) never
/// intersects: its whole visual is the caret, painted later.
def ply_merge_one (sel : Selection) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    let lo : I64 := Selection.start sel in
    let hi : I64 := Selection.stop sel in
    if Bool.not (lo < row.stop)
    then segs
    else if Bool.not (row.start < hi)
    then segs
    else ply_merge_hit lo hi row segs

/// The intersecting case: the covered CELL span, then the merge. The
/// cut is byte-to-cell (`Text.col_of_byte`), clamped to the row -- a
/// selection beginning before the row covers from cell 0, one ending
/// past it covers through the last cell.
def ply_merge_hit (lo : I64) (hi : I64) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    let total : I64 := Text.width row.text in
    let c0 : I64 := clamp (Text.col_of_byte row.text (lo - row.start)) 0 total in
    let c1 : I64 := clamp (Text.col_of_byte row.text (hi - row.start)) 0 total in
    if Bool.not (c0 < c1)
    then segs
    else
        let segs2 := segs in
        let head : List TextSegment := Text.slice_spans segs2 0 c0 in
        let mid : List TextSegment :=
            ply_map_bg (Text.slice_spans segs2 c0 c1) in
        let tail : List TextSegment :=
            Text.slice_spans segs2 c1 (Text.width_spans segs2) in
        ply_join3 head mid tail

/// The selection background's style: a blue that keeps a black
/// foreground legible and reads on both light and dark terminals.
pub def View.selection_style : TextStyle :=
    { style_default with bg := Option.some Color.blue }

// ── LSP diagnostics: the underline layer and the gutter mark ──────────────
//
// A DIAGNOSTIC IS AN UNDERLINE, NOT A BACKGROUND, and that is a layering
// decision rather than a cosmetic one. Selections are backgrounds (this file's
// header), so a diagnostic painting a `bg` of its own would ERASE the selection
// it covers -- and the squiggle's job is to annotate the text the caret is
// acting on, not to hide it. An underline composes with a fg, with bold, with a
// selection's bg and with the caret's reverse, because `style_merge` ORs the
// attributes instead of replacing them.
//
// SO THE MERGE IS INVERTED RELATIVE TO THE OTHER LAYERS. `ply_map_bg` merges
// the selection style as `style_merge seg.style View.selection_style`; that
// works because the selection style carries a `bg` and `style_merge` takes the
// TOP's set fields. Here the underline is a single attribute, so the merge is
// written as `style_merge View.underline_style seg.style` -- the cell's own
// style on top, which keeps every field it already had and ORs the underline in.

/// The diagnostics layer's style: an underline and nothing else.
///
/// NO `bg`, NO `fg`, NO `reverse` -- deliberately. `style_merge` ORs the booleans
/// and takes the top's set colors, so a style that sets nothing but the
/// underline can be merged over ANY cell without changing what the cell already
/// says. That is what makes this one style serve every severity without a
/// per-severity table.
pub def View.underline_style : TextStyle :=
    { style_default with underline := true }

/// The gutter mark for an LSP severity: 1 = error, 2 = warning, 3 =
/// information, 4 = hint (the protocol's own numbers, passed through by the
/// client rather than re-encoded). Anything else -- including 0, which is not a
/// protocol severity -- answers `""`, so an unrecognized severity marks nothing
/// rather than inventing a symbol.
///
/// ONE CELL EACH, because the mark replaces a single gutter cell (see
/// `View.gutter_label_with_mark`); a two-cell mark would shift the line numbers.
pub def View.gutter_mark_for_severity (severity : I64) : String :=
    if I64.beq severity 1 then "E"
    else if I64.beq severity 2 then "W"
    else if I64.beq severity 3 then "I"
    else if I64.beq severity 4 then "H"
    else ""

/// The gutter's label with a diagnostic mark in its LEADING cell: the mark
/// character when the row carries a diagnostic, a space otherwise.
///
/// THE NUMBERS DO NOT MOVE. `View.gutter_label` right-aligns the digits in the
/// `View.gutter_width - 1` cells after the leading one, so overwriting that
/// leading cell with a mark leaves every line number exactly where it was --
/// which is what makes a gutter with marks still readable as a column of
/// numbers rather than a ragged one.
pub def View.gutter_label_with_mark (line : I64) (severity : I64) : String :=
    let plain : String := View.gutter_label line in
    let mark : String := View.gutter_mark_for_severity severity in
    let first : String := if String.beq mark "" then " " else mark in
    String.concat first (String.slice plain 1 (String.length plain - 1))

/// Merge the selection background onto a covered segment.
#[partial]
def ply_map_bg (segs : List TextSegment) : List TextSegment :=
    match segs {
        List.empty => List.empty,
        List.cons one rest =>
            List.cons (mk_text_segment one.text (style_merge one.style View.selection_style))
                (ply_map_bg rest)
    }

/// Concatenate three segment lists.
#[partial]
def ply_join3 (a : List TextSegment) (b : List TextSegment) (c : List TextSegment)
    : List TextSegment :=
    List.append a (List.append b c)

// ── The primary head ───────────────────────────────────────────────────────

/// Reverse the primary head's cell on the row: the caret's block. The
/// head is a BYTE offset; its cell is `Text.col_of_byte` of the row's
/// text. A head past the content (end-of-line, the common case) pads
/// the row with one space so the caret still paints -- the same rule
/// tui's `text_input` leaf states for a cursor past the value's end.
///
/// The guard is the row membership test: the caret paints on the row
/// whose `[start, stop]` contains the head. A head at the START of the
/// next line belongs to that line, not to this one's trailing pad.
def ply_reverse_primary_head (sel : Selections) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    match Selections.primary_sel sel {
        Option.none => segs,
        Option.some one => ply_reverse_if_on_row one row segs
    }

/// The head's row-membership guard and its reversal, split so the
/// selection is matched into its fields exactly once (the same
/// read-once discipline `selection.mo` states).
def ply_reverse_if_on_row (one : Selection) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    match one {
        { head, .. } =>
            if Bool.or (Bool.not (row.start < head + 1)) (Bool.not (head < row.stop + 1))
            then segs
            else ply_reverse_head_cell head row segs
    }

/// The head cell's reversal, for a head inside `[start, stop]`.
def ply_reverse_head_cell (head : I64) (row : RowView) (segs : List TextSegment)
    : List TextSegment :=
    let col : I64 := Text.col_of_byte row.text (head - row.start) in
    if col < Text.width row.text
    then ply_reverse_at col segs
    else ply_append_caret segs

/// Reverse the cell at `col` within the segments: cut head / one cell
/// / tail, merge reverse onto the middle, join. A `col` of 0 gives an
/// empty head -- `slice_spans` answers the empty list and the join is
/// the identity, so there is no case of its own.
def ply_reverse_at (col : I64) (segs : List TextSegment) : List TextSegment :=
    let segs2 := segs in
    let head : List TextSegment := Text.slice_spans segs2 0 col in
    let mid : List TextSegment :=
        ply_map_rev (Text.slice_spans segs2 col (col + 1)) in
    let tail : List TextSegment :=
        Text.slice_spans segs2 (col + 1) (Text.width_spans segs2) in
    ply_join3 head mid tail

/// The caret past the content: pad the row with one space segment,
/// reversed, so the caret paints in the first cell past the text.
def ply_append_caret (segs : List TextSegment) : List TextSegment :=
    List.append segs (List.cons (mk_text_segment " " View.caret_style) List.empty)

/// Merge reverse video onto a covered segment.
#[partial]
def ply_map_rev (segs : List TextSegment) : List TextSegment :=
    match segs {
        List.empty => List.empty,
        List.cons one rest =>
            List.cons (mk_text_segment one.text (style_merge one.style View.caret_style))
                (ply_map_rev rest)
    }

/// The caret's style: reverse video, the same visual tui's
/// `text_input` cursor uses (`underline_at`'s recorded finding: an
/// underline alone reads as "no caret" on real screens).
pub def View.caret_style : TextStyle :=
    { style_default with reverse := true }

// ── The gutter ─────────────────────────────────────────────────────────────

/// The gutter's label for a row: the line number right-aligned in
/// `View.gutter_width - 1` cells, then one space. `(line + 1)` because
/// editors number from 1 while the rope numbers from 0.
pub def View.gutter_label (line : I64) : String :=
    let digits : String := I64.to_string (line + 1) in
    let pad : I64 := (View.gutter_width - 1) - Text.width digits in
    String.concat (ply_spaces (if pad < 1 then 0 else pad)) (String.concat digits " ")

/// The gutter's style: dim, so the numbers never compete with the text.
pub def View.gutter_style : TextStyle :=
    { style_default with dim := true }

/// The pane divider's style when it BORDERS THE FOCUSED PANE: bright rather than
/// dim, so which pane has the caret is readable from the layout alone.
///
/// THIS IS WHY THE DIVIDER CARRIES A MARK AT ALL. Two panes on one file differ only
/// in their carets, and a caret is a one-cell mark on a screen of text; the divider
/// beside it is a full-height (or full-width) line, so marking it is the cheapest
/// unambiguous focus signal the layout can offer. The dim style is still used for
/// the dividers that touch no focused pane, so the bright one means something.
pub def View.divider_focus_style : TextStyle :=
    { style_default with bold := true }

// ── The status line ────────────────────────────────────────────────────────

/// The status line's segments: mode, path, `line:col`, dirty flag and
/// the pending chord -- each its own segment so the styles compose
/// (the mode is bold, the rest plain).
///
/// THE COMMAND LINE WINS OVER EVERYTHING: while the editor is on a `:`
/// line, that row IS the line -- `:` plus what has been typed plus the
/// caret, the way every modal editor shows it. Without this the typed text
/// lives only in `Mode.command`'s payload and the user types blind, which is
/// indistinguishable from a dead key.
///
/// THE CARET IS AN APPENDED BLOCK, not a hardware cursor: the row is built
/// as segments, so a reversed space at the end is the caret -- the same
/// "reverse video is the caret" rule the text area's own rows follow (there
/// is no cell to reverse on an empty line, so a space is added).
///
/// THE STATUS MESSAGE IS SECOND -- when a command printed one (`:`
/// commands, rejections, a save's path), it is the whole status line: a
/// report and the position would fight for one row, and the report is what
/// the user just asked for.
pub def View.status_segments (st : EditorState) : List TextSegment :=
    match EditorState.mode_of st {
        Mode.command line => ply_command_line ":" line,
        Mode.search query => ply_command_line "/" query,
        // THE DIALOG OWNS THE FILTER, so the status line says what it says in
        // every other mode: the current message, else the position. A second
        // copy of the filter here was a second truth about the query, and it
        // disagreed with the dialog as soon as the dialog had its own row.
        Mode.picker _ _ => ply_status_or_message st,
        _ => ply_status_or_message st
    }

/// The status row when the editor is not on a command line: the message if
/// one was printed, the position otherwise.
def ply_status_or_message (st : EditorState) : List TextSegment :=
    let msg : String := EditorState.status_of st in
    if Bool.not (String.is_empty msg)
    then List.cons (mk_text_segment msg style_default) List.empty
    else ply_status_full st

/// A typing line as two segments: its `prompt` (`:` or `/`) plus the text
/// typed so far, then the caret's reversed space. Both styles are the
/// default; the line is not a report, so nothing about it is emphasised.
///
/// THE PROMPT IS A PARAMETER, not a `:`. The `/` line is the same row with a
/// different sigil, and a second def would be a second place for the caret
/// rule to drift -- a user typing blind on one of them is the bug the whole
/// row exists to prevent.
def ply_command_line (prompt : String) (line : String) : List TextSegment :=
    let typed : TextSegment := mk_text_segment (String.concat prompt line) style_default in
    let caret : TextSegment := mk_text_segment " " View.caret_style in
    List.cons typed (List.cons caret List.empty)

/// The picker's filter is the DIALOG's own row (`ply_picker_filter_segments`),
/// so there is no status-line version of it: a second copy would be a second
/// truth about the query.

/// The picker's filter row: the prompt, the filter and the count of what it
/// matched (`3/17`), so a filter that hides everything says so on the row the
/// user is typing on rather than by an empty list they have to interpret.
def ply_picker_line (st : EditorState) (query : String) : List TextSegment :=
    let matched : I64 := List.length (Picker.rank (EditorState.picker_files_of st) query) in
    let total : I64 := List.length (EditorState.picker_files_of st) in
    let count : String :=
        String.concat (I64.to_string matched) (String.concat "/" (I64.to_string total)) in
    let typed : TextSegment :=
        mk_text_segment (String.concat "> " (String.concat query (String.concat "   " count)))
            style_default in
    let caret : TextSegment := mk_text_segment " " View.caret_style in
    List.cons typed (List.cons caret List.empty)

/// The full status line, for the quiet case.
def ply_status_full (st : EditorState) : List TextSegment :=
    match EditorState.active_doc st {
        Option.none => List.cons (mk_text_segment "[no buffer]" style_default) List.empty,
        Option.some doc => ply_status_doc st doc
    }

/// The document-bearing status line. The document is read four times
/// (rope, head, path, dirty) and is not `Copy` (its history holds a
/// `BTreeMap`), so the reads share one handle.
def ply_status_doc (st : EditorState) (doc : Document) : List TextSegment :=
    let doc2 := doc in
    let rope : Rope := ply_doc_rope doc2 in
    let head : I64 := ply_primary_head st in
    let line : I64 := Rope.line_of rope head in
    let ls : I64 := Rope.line_start rope line in
    let line_text : String := Rope.slice rope ls (Rope.line_content_end rope line - ls) in
    let col : I64 := Text.col_of_byte line_text (head - ls) + 1 in
    let mode : String := ply_mode_name (EditorState.mode_of st) in
    let path : String := ply_path doc2 in
    let dirty : String := if ply_doc_dirty doc2 then " [+]" else "" in
    let pending : String := ply_pending_name (EditorState.pending_of st) in
    ply_status_join mode path (I64.to_string (line + 1)) (I64.to_string col) dirty pending

/// The status line's segments from its parts: mode bold, the rest
/// plain, the dirty flag riding the position segment. The right half
/// opens with ONE SPACE so the position never crowds the path --
/// without it the row reads "normal [scratch]1:1", the two halves
/// run together.
def ply_status_join (mode : String) (path : String) (line : String) (col : String)
    (dirty : String) (pending : String) : List TextSegment :=
    let bold : TextStyle := { style_default with bold := true } in
    let left : TextSegment :=
        mk_text_segment (String.concat mode (String.concat " " path)) bold in
    let right : TextSegment :=
        mk_text_segment
            (String.concat " "
                (String.concat (String.concat line (String.concat ":" col))
                    (String.concat dirty (String.concat " " pending))))
            style_default in
    List.cons left (List.cons right List.empty)

/// The mode's display name, from the mode-table name the keymap
/// already owns -- one mapping, not two.
def ply_mode_name (m : Mode) : String :=
    match Keymap.mode_table m {
        Option.some t => t,
        Option.none => "?"
    }

/// The path, or `[scratch]` for a pathless document.
def ply_path (doc : Document) : String :=
    match doc {
        { path, .. } =>
            match path {
                Option.some p => p,
                Option.none => "[scratch]"
            }
    }

/// The dirty flag: the current revision is not the saved one. The rule
/// lives in `model.mo`'s `Document.dirty` -- one definition, so the
/// status line's `[+]` and the `Space q` refusal cannot disagree.
def ply_doc_dirty (doc : Document) : Bool := Document.dirty doc

/// The pending chord's display: the keys typed so far, or "" when
/// none. One character per key; a non-character key contributes its
/// name in brackets.
#[partial]
def ply_pending_name (keys : List Key) : String :=
    match keys {
        List.empty => "",
        List.cons one rest =>
            String.concat (ply_key_name one) (ply_pending_name rest)
    }

/// One key's display name.
def ply_key_name (k : Key) : String :=
    match k {
        Key.char c => c,
        Key.escape => "<esc>",
        Key.enter => "<enter>",
        Key.tab => "<tab>",
        Key.backspace => "<bs>",
        Key.up => "<up>",
        Key.down => "<down>",
        Key.left => "<left>",
        Key.right => "<right>",
        Key.home => "<home>",
        Key.end => "<end>",
        Key.page_up => "<pgup>",
        Key.page_down => "<pgdn>",
        Key.delete => "<del>",
        Key.insert => "<ins>",
        Key.function_key n => "<F" ++ I64.to_string n ++ ">",
        Key.ctrl c => "<C-" ++ c ++ ">",
        Key.alt c => "<A-" ++ c ++ ">",
        // THE MODIFIER IN FRONT OF THE KEY IT WRAPS, the same spelling the
        // other two modifiers use -- `shift-enter` is written `<S-<enter>>`
        // rather than losing the shift, which is the only thing that
        // distinguishes it from Enter (`Key.shift`'s own note).
        Key.shift inner => "<S-" ++ String.concat (ply_key_name inner) ">"
    }

// ── The view ────────────────────────────────────────────────────────────────

/// The editor's whole view: the text area (gutter + styled rows) above
/// the status line. `tui::App`'s `view` field -- `render` walks this
/// tree into the `Screen` the loop diffs.
pub def View.view (st : EditorState) : Widget :=
    Widget.column (ply_view_children st)

/// The column's children: the text area fills, the status line is one
/// row. Built as a def so the list literal is never in an argument
/// position (the two-host inference gotcha).
///
/// THE PICKER IS A DIALOG OVER THE BUFFER, not a replacement for it. While it
/// is open the buffer is still painted underneath (so the frame shows where you
/// are and what the list is about), and the picker is stacked in a centered
/// bordered box on top. `tui` has no modal leaf, so this is `Widget.stack` plus
/// `center_rect_in`'s padding: the box's own children are painted over the
/// buffer's cells, and the rows the box does not cover keep the buffer.
def ply_view_children (st : EditorState) : List SizedWidget :=
    match EditorState.mode_of st {
        Mode.picker _ _ => ply_picker_dialog_children st,
        Mode.hover text scroll => ply_hover_dialog_children st (hover_dialog text scroll),
        Mode.confirm kind selected =>
            ply_confirm_dialog_children st (confirm_dialog kind selected),
        // THE KEY GUIDE READS THE BINDING TABLE ON EVERY FRAME, which is what
        // makes it describe the keymap a `config.toml` produced rather than a
        // table compiled in beside it.
        Mode.help from selected _scroll =>
            ply_help_dialog_children st (key_guide_dialog from (guide_rows st from) selected),
        // THE BROWSER IS ITS OWN BOX, not a `tui` dialog: its rows carry a `[+]`
        // marker and its filter line shows a match count, neither of which a
        // `DialogModel` body row can style. `ply_browser_dialog` lays it out with
        // the picker's own width/height rules, which is the shape it matches.
        Mode.browser query selected =>
            ply_browser_dialog_children st query selected,
        // THE COMPLETION BOX SITS AT THE CARET'S ROW, unlike every other dialog:
        // a completion describes the word being typed, so a box in the middle of the
        // screen would be nowhere near it. See `ply_completion_dialog`.
        Mode.complete _prefix_start selected =>
            ply_completion_dialog_children st selected,

        _ => ply_buffer_children st
    }

/// The buffer's area and the status line -- the ordinary frame.
def ply_buffer_children (st : EditorState) : List SizedWidget :=
    List.cons (ply_body_area st (ply_body_widget st)) (List.cons (ply_status_row st) List.empty)

/// The body's area sized to fill, around `inner` -- the one place the text
/// area's layout size is stated, so the picker's dialog and the plain buffer
/// cannot disagree about it.
def ply_body_area (st : EditorState) (inner : Widget) : SizedWidget :=
    sized (LayoutSize.fill 1) inner

/// The body: one buffer, or the pane tree when the editor is split.
///
/// THE SPLIT AND THE UNSPLIT FRAMES DIVERGE HERE AND NOWHERE ELSE. Everything
/// above this (`ply_view_children`, the dialogs) talks about the body as one
/// widget, so a dialog stacks over a split exactly as it stacks over a buffer.
def ply_body_widget (st : EditorState) : Widget :=
    match EditorState.split_of st {
        Option.none => ply_buffer_widget st,
        Option.some tree => ply_split_widget st tree
    }

/// The split: children laid out by `tui::layout`, each pane drawn as its own
/// buffer view, with a one-cell separator between them.
///
/// THE FOCUSED PANE IS DRAWN FROM THE STATE'S CARET, every other pane from its
/// own. That is what keeps `commands.mo` pane-free: a motion moves the state, and
/// only the focused pane has to follow it. The others keep the caret they were
/// left with, which is the whole point of a split.
///
/// THE SEPARATOR IS DRAWN AS A LAYOUT COLUMN OF ONE CELL rather than by insetting
/// each pane: `layout_row`/`layout_column` tile their children, so reserving a
/// fixed cell between two `fill`s is the way to get a visible divider without
/// arithmetic on the rects. It carries the focus mark, because "which pane am I
/// in" is otherwise invisible in a two-pane view of the same file.
def ply_split_widget (st : EditorState) (tree : SplitTree) : Widget :=
    ply_split_go st tree (EditorState.focus_of st)

/// The tree walk: each `vsplit`/`hsplit` becomes a row/column of its children with
/// a separator between. The focus index follows the same left-to-right order
/// `panes_of` counts in, which is why it is threaded through and decremented by
/// the left side's size.
///
/// `#[terminating]` because the subtree is reached through a `Shared` handle
/// (`(r)`) -- the child is still a structural subterm, but
/// the checker cannot see through the accessor, and the two children are read
/// twice (their size in `panes_of`, then the recursion) so one handle each is
/// what the affine rule asks for.
#[terminating]
def ply_split_go (st : EditorState) (tree : SplitTree) (focus : I64) : Widget :=
    match tree {
        SplitTree.leaf _ => ply_pane_widget st tree focus,
        SplitTree.vsplit l r =>
            let left_count : I64 := List.length (panes_of l) in
            let left : SizedWidget :=
                sized (LayoutSize.fill 1) (ply_split_go st ((l)) focus) in
            let right : SizedWidget :=
                sized (LayoutSize.fill 1)
                    (ply_split_go st ((r)) (focus - left_count)) in
            Widget.row
                (List.cons left
                    (List.cons
                        (ply_separator_at false
                            (ply_divider_focused focus left_count))
                        (List.cons right List.empty))),
        SplitTree.hsplit l r =>
            let left_count : I64 := List.length (panes_of l) in
            let top : SizedWidget :=
                sized (LayoutSize.fill 1) (ply_split_go st ((l)) focus) in
            let bottom : SizedWidget :=
                sized (LayoutSize.fill 1)
                    (ply_split_go st ((r)) (focus - left_count)) in
            Widget.column
                (List.cons top
                    (List.cons
                        (ply_separator_at true
                            (ply_divider_focused focus left_count))
                        (List.cons bottom List.empty)))
    }

// ── pane geometry ─────────────────────────────────────────────────────────
//
// WHICH PANE A CLICK LANDED IN, and which pane lies in a given DIRECTION, are the
// same question asked two ways: both need every pane's RECTANGLE, which until now
// existed only inside the layout pass and was thrown away. `view.mo` is where it can
// be computed -- it owns the layout sizes -- so it is where these live.
//
// THE WALK MIRRORS `ply_split_go` EXACTLY, and that mirroring is the correctness
// argument: the same sizes, the same row/column choice, the same one-cell divider.
// A rect computed by any other rule would disagree with what is painted, which is
// the one bug a click handler must not have.

/// Every pane's rectangle, in the same left-to-right/top-to-bottom order
/// `panes_of` counts in -- so index `i` here is pane `i` everywhere.
pub def ply_pane_rects (st : EditorState) (tree : SplitTree) : List Rect :=
    ply_rects_go tree (ply_body_rect st)

/// The body's rectangle: the whole terminal less the status row.
///
/// THE SAME ARITHMETIC AS `View.text_height`/`ply_body_area`, spelled here because a
/// `Rect` is what the layout functions take. `rows - 1` is the status line; a
/// terminal too short for both has no body at all.
def ply_body_rect (st : EditorState) : Rect :=
    let rows : I64 := EditorState.rows_of st in
    let cols : I64 := EditorState.cols_of st in
    { x := 0, y := 0, width := cols, height := if rows < 2 then 0 else rows - 1 }

/// The rectangles under `area`, one per pane in the tree.
#[terminating]
def ply_rects_go (tree : SplitTree) (area : Rect) : List Rect :=
    match tree {
        SplitTree.leaf _pane => List.cons area List.empty,
        SplitTree.vsplit l r =>
            // A ROW OF TWO, with a one-cell divider: the same sizes `ply_split_go`
            // gives the layout, so the halves land where they are painted.
            let parts : List Rect :=
                layout_row area
                    (List.cons (LayoutSize.fill 1)
                        (List.cons (LayoutSize.fixed 1) (List.cons (LayoutSize.fill 1) List.empty))) in
            ply_rects_join l r parts,
        SplitTree.hsplit l r =>
            let parts : List Rect :=
                layout_column area
                    (List.cons (LayoutSize.fill 1)
                        (List.cons (LayoutSize.fixed 1) (List.cons (LayoutSize.fill 1) List.empty))) in
            ply_rects_join l r parts
    }

/// The two children's rectangles appended from a three-cell split: `[left,
/// divider, right]`. `SplitTree` is `Copy`, so the children read as bare values.
#[terminating]
def ply_rects_join (left : SplitTree) (right : SplitTree) (parts : List Rect)
    : List Rect :=
    match parts {
        List.empty => List.empty,
        List.cons lrect rest => ply_rects_right left right lrect rest
    }

/// The right half, once the left rectangle is in hand. A SEPARATE DEF because a match
/// nested inside a match arm is the shape this checker reports as a parse error at the
/// enclosing def -- the mote's standing rule for exactly this.
#[terminating]
def ply_rects_right (left : SplitTree) (right : SplitTree) (lrect : Rect)
    (rest : List Rect) : List Rect :=
    match rest {
        List.cons _divider after => ply_rects_right_of left right lrect after,
        List.empty => ply_rects_go left lrect
    }

/// The right rectangle, taken from the cells after the divider. Split again because a
/// NESTED CONSTRUCTOR PATTERN (`List.cons _ (List.cons r _)`) is what this checker
/// refuses, not the nesting of matches.
#[terminating]
def ply_rects_right_of (left : SplitTree) (right : SplitTree) (lrect : Rect)
    (after : List Rect) : List Rect :=
    match after {
        List.cons rrect _end =>
            List.append (ply_rects_go left lrect)
                (ply_rects_go right rrect),
        List.empty => ply_rects_go left lrect
    }

/// The pane index a terminal cell falls in, or `none` when the point is off the body
/// (the status line, or a resize mid-frame).
///
/// THE DIVIDER CELLS ARE NOBODY'S. A click on the one-cell divider between two panes
/// resolves to `none` rather than to the nearer pane, because a divider is not a pane
/// and guessing would move the caret in a buffer the user did not point at.
pub def ply_pane_at_point (st : EditorState) (tree : SplitTree) (row : I64) (col : I64)
    : Option I64 :=
    ply_pane_hit (ply_pane_rects st tree) row col 0

/// The hit test over the rectangle list.
#[terminating]
def ply_pane_hit (rects : List Rect) (row : I64) (col : I64) (i : I64) : Option I64 :=
    match rects {
        List.empty => Option.none,
        List.cons one rest =>
            if ply_rect_has one row col then Option.some i else ply_pane_hit rest row col (i + 1)
    }

/// Whether a cell falls inside `r` (half-open, as every rect in `tui` is).
pub def ply_rect_has (r : Rect) (row : I64) (col : I64) : Bool :=
    Bool.and (Bool.and (Bool.not (row < r.y)) (row < r.y + r.height))
        (Bool.and (Bool.not (col < r.x)) (col < r.x + r.width))

/// The byte offset a click at `(row, col)` in pane `index` names.
///
/// THE MAPPING IS THE REVERSE OF THE PAINT, and every constant here is one the renderer
/// uses: the row is `y - pane.y` down from the pane's own window, the column is
/// `x - pane.x - gutter_width` across it, and the byte comes from the same `RowView`
/// the row was drawn from. `ply_row_offset` is what turns a column into a byte.
///
/// A CLICK PAST THE LAST DISPLAYED LINE LANDS ON THE LAST ONE, which is what every
/// editor does and what keeps the answer total: the rows list is shorter than the text
/// area when the window reaches the buffer's end, and returning `none` there would make
/// a click below the text do nothing at all.
pub def ply_point_offset (st : EditorState) (tree : SplitTree) (index : I64) (row : I64)
    (col : I64) : Option I64 :=
    match pane_at tree index {
        Option.none => Option.none,
        Option.some pane => ply_point_for_pane st tree pane index row col
    }

/// The click, with the pane in hand: its rectangle, its buffer and ITS OWN window.
///
/// THE WINDOW COMES FROM THE PANE, not from the state. A click must resolve against what
/// the pane is actually showing -- that is the whole reason per-pane windows exist, and
/// reading the state's would resolve a click in an unfocused pane against the focused
/// pane's rows.
def ply_point_for_pane (st : EditorState) (tree : SplitTree) (pane : Pane) (index : I64)
    (row : I64) (col : I64) : Option I64 :=
    let shared_pane := pane in
    match ply_nth_rect (ply_pane_rects st tree) index {
        Option.none => Option.none,
        Option.some pane_rect =>
            match ply_nth_doc (EditorState.docs_of st) (pane_index shared_pane) {
                Option.none => Option.none,
                Option.some doc =>
                    ply_point_in_doc st doc pane_rect (pane_scroll shared_pane)
                        (pane_hscroll shared_pane) row col
            }
    }

/// The offset inside `doc` for a click at `(row, col)`, given the pane's rectangle and
/// the window that rectangle is showing.
def ply_point_in_doc (st : EditorState) (doc : Document) (pane_rect : Rect) (stored_line : I64)
    (stored_col : I64) (row : I64) (col : I64) : Option I64 :=
    let shared := doc in
    let height : I64 := View.text_height (EditorState.rows_of st) in
    let width : I64 := View.text_width (EditorState.cols_of st) in
    let first : I64 := ply_first_visible_from st shared stored_line in
    let left : I64 := ply_left_col_from st shared stored_col in
    let rows : List RowView := View.rows shared first height in
    let down : I64 := row - pane_rect.y in
    let across : I64 := col - pane_rect.x - View.gutter_width in
    ply_clicked_row rows down across left

/// One clicked row: `down` rows into the displayed list, `across` columns across the
/// text (already past the gutter), `left` the horizontal window and `width` its size.
///
/// A CLICK ON THE GUTTER LANDS AT THE LINE'S START (a negative `across`), which is how a
/// reader selects a line by clicking its number.
#[terminating]
def ply_clicked_row (rows : List RowView) (down : I64) (across : I64) (left : I64)
    : Option I64 :=
    match rows {
        List.empty => Option.none,
        List.cons one rest =>
            if down < 1
            then Option.some (ply_row_offset one across left)
            else ply_clicked_row rest (down - 1) across left
    }

/// The byte offset of column `across` on `row`, clamped into the row's own text.
///
/// A CLICK PAST THE LINE'S END LANDS AT ITS END, not at its start and not on the next
/// line: `Text.byte_at_col` already clamps, which is the behaviour every editor has.
pub def ply_row_offset (row : RowView) (across : I64) (left : I64) : I64 :=
    let text : String := RowView.text_of row in
    let start : I64 := RowView.start_of row in
    // A CLICK ON THE GUTTER IS THE LINE'S FIRST BYTE. `across` is negative there because
    // the gutter's cells were subtracted, and `Text.byte_at_col` would clamp a negative
    // column to 0 anyway -- but saying it here is what the intent reads as.
    //
    // `left` IS NOT PART OF THE TEST. An earlier draft refused any click when `left < 1`,
    // which is TRUE FOR EVERY UNSROLLED BUFFER: a horizontal scroll of 0 means "the window
    // starts at column 0", not "there is no window", and `across + left` already adds it.
    // That draft made every click at scroll 0 land on the line's first byte.
    if across < 0
    then start
    else ply_offset_at_col text start (across + left)

/// The byte for a display column, through the same `Text.byte_at_col` the renderer uses
/// in reverse.
def ply_offset_at_col (text : String) (start : I64) (col : I64) : I64 :=
    I64.add start (Text.byte_at_col text col)

/// The pane that lies in `direction` from the focused pane, or `none`.
///
/// THIS IS THE GEOMETRIC WALK THE PLAN NAMED AS A LIMITATION. `Ctrl-w h`/`k` used to
/// mean "previous pane" because a direction was mapped onto the tree's index order --
/// exact for a row of panes, wrong for a grid. Comparing RECTANGLES makes it exact in
/// both: among the panes that are wholly on the wanted side, take the nearest, and
/// break a tie by overlap on the other axis (which is what a reader expects: "the pane
/// to the left" is the one that shares rows with you).
///
/// A DIRECTION WITH NOTHING IN IT IS `none`, so the caller can leave the focus alone
/// rather than wrapping -- wrapping east from the last column would jump the caret to
/// the far side of the screen, which no editor does for a directional key.
pub def ply_pane_direction (st : EditorState) (tree : SplitTree) (from : I64) (delta_row : I64)
    (delta_col : I64) : Option I64 :=
    // THE LIST IS READ TWICE (the focused rect, then the walk), and a `List` is not
    // `Copy`, so one handle serves both -- the affine rule's own remedy.
    let shared := (ply_pane_rects st tree) in
    match ply_nth_rect shared from {
        Option.none => Option.none,
        Option.some here => ply_nearest_in shared here delta_row delta_col 0 (0 - 1) (0 - 1)
    }

/// The `i`th rectangle, or `none`.
#[terminating]
def ply_nth_rect (rects : List Rect) (i : I64) : Option Rect :=
    match rects {
        List.empty => Option.none,
        List.cons one rest => if i < 1 then Option.some one else ply_nth_rect rest (i - 1)
    }

/// The nearest rectangle in a direction, as `(index, distance)` accumulated.
///
/// `best` and `best_key` BOTH START AT `-1`, and that is load-bearing: an index of 0 is a
/// real answer (the first pane), so 0 cannot double as "nothing found yet" -- an empty
/// direction would otherwise report pane 0. The key is the primary distance (along the
/// direction) times a large constant plus the secondary one (the gap on the other axis),
/// so a nearer pane always wins and an aligned one wins a tie.
#[terminating]
def ply_nearest_in (rects : List Rect) (here : Rect) (delta_row : I64) (delta_col : I64)
    (i : I64) (best : I64) (best_key : I64) : Option I64 :=
    match rects {
        List.empty => ply_best_index best,
        List.cons one rest =>
            let key : I64 := ply_direction_key here one delta_row delta_col in
            if I64.lt key 0
            then ply_nearest_in rest here delta_row delta_col (i + 1) best best_key
            else if I64.lt best_key 0
            then ply_nearest_in rest here delta_row delta_col (i + 1) i key
            else if I64.lt key best_key
            then ply_nearest_in rest here delta_row delta_col (i + 1) i key
            else ply_nearest_in rest here delta_row delta_col (i + 1) best best_key
    }

/// The best index found, or `none` when nothing was in the direction.
def ply_best_index (best : I64) : Option I64 :=
    if I64.lt best 0 then Option.none else Option.some best

/// A candidate's distance key in a direction, or `-1` when it is not in that direction.
///
/// THE SIDES ARE COMPARED WITH THE FOCUSED RECT'S EDGES, and the axis opposite the
/// direction only breaks ties: `row * 1000 + col` for a horizontal move means the
/// nearest column wins and, among equals, the pane sharing the most rows.
pub def ply_direction_key (here : Rect) (there : Rect) (delta_row : I64) (delta_col : I64)
    : I64 :=
    if I64.lt delta_col 0
    then ply_key_left here there
    else if I64.lt 0 delta_col
    then ply_key_right here there
    else if I64.lt delta_row 0
    then ply_key_up here there
    else ply_key_down here there

/// A pane to the LEFT: wholly left of `here`, keyed by gap then row distance.
///
/// THE COMPARISON IS `there`'s RIGHT EDGE AGAINST `here`'s LEFT ONE, and the `+ 1` an
/// earlier draft carried was a real bug: a pane whose right edge sits exactly where this
/// one begins (`there.x + there.width == here.x`) IS to the left of it, and the `+ 1`
/// rejected it. It also let a pane that merely overlaps count as "left" when the edges
/// differed by one -- either way the direction walk answered the wrong pane or nothing.
///
/// The divider cell between two panes is the gap the subtraction measures, so the gap is
/// always at least one for a real neighbour.
def ply_key_left (here : Rect) (there : Rect) : I64 :=
    if Bool.not (there.x + there.width < here.x)
    then 0 - 1
    else I64.add (I64.mul (here.x - (there.x + there.width)) 1000)
        (ply_axis_gap here.y there.y)

/// A pane to the RIGHT.
def ply_key_right (here : Rect) (there : Rect) : I64 :=
    if Bool.not (here.x + here.width < there.x)
    then 0 - 1
    else I64.add (I64.mul (there.x - (here.x + here.width)) 1000)
        (ply_axis_gap here.y there.y)

/// A pane ABOVE: wholly above `here`, keyed by gap then column distance. `ply_key_left`'s
/// edge rule, on the other axis.
def ply_key_up (here : Rect) (there : Rect) : I64 :=
    if Bool.not (there.y + there.height < here.y)
    then 0 - 1
    else I64.add (I64.mul (here.y - (there.y + there.height)) 1000)
        (ply_axis_gap here.x there.x)

/// A pane BELOW.
def ply_key_down (here : Rect) (there : Rect) : I64 :=
    if Bool.not (here.y + here.height < there.y)
    then 0 - 1
    else I64.add (I64.mul (there.y - (here.y + here.height)) 1000)
        (ply_axis_gap here.x there.x)

/// The gap between two intervals' starts -- the tie-breaker's secondary term. An
/// absolute difference, so a pane slightly to the left and one slightly to the right of
/// the focused pane are equally "aligned".
pub def ply_axis_gap (a : I64) (b : I64) : I64 :=
    if I64.lt a b then b - a else a - b

/// Whether a node's divider borders the focused pane.
///
/// THE DIVIDER SITS BETWEEN THE NODE'S TWO CHILDREN, so "bordering the focused pane"
/// means the focus is the LAST pane of the left side or the FIRST of the right --
/// the two panes the line actually touches. Marking the divider for any focus inside
/// the node would light up every divider on the path to the caret, which says
/// nothing a reader could not already see.
pub def ply_divider_focused (focus : I64) (left_count : I64) : Bool :=
    Bool.or (I64.beq focus (left_count - 1)) (I64.beq focus left_count)

/// The divider between two panes: one cell, DIM when it touches no focused pane and
/// BRIGHT when it does.
///
/// `horizontal` is the divider's own orientation -- a `vsplit` (children side by
/// side) draws a VERTICAL divider, one column wide, and stacks are separated by a
/// one-row horizontal rule.
def ply_separator (horizontal : Bool) : SizedWidget :=
    ply_separator_at horizontal false

/// The divider, told whether it borders the focused pane.
pub def ply_separator_at (horizontal : Bool) (focused : Bool) : SizedWidget :=
    let glyph : String := if horizontal then ply_rule_row else "│" in
    let size : LayoutSize := if horizontal then LayoutSize.fixed 1 else LayoutSize.fixed 1 in
    let style : TextStyle :=
        if focused then View.divider_focus_style else View.gutter_style in
    sized size (with_style style (label glyph))

/// A one-row rule wide enough for the widest terminal this editor expects.
def ply_rule_row : String := String.repeat "─" 240

/// One pane: its buffer, from its own caret and scroll.
///
/// THE FOCUSED PANE'S CARET IS THE STATE'S. A motion in `commands.mo` moves the
/// state and knows nothing about panes, so the pane on screen has to read it from
/// there -- `pane_from_state` is the other direction and runs on a focus change.
def ply_pane_widget (st : EditorState) (tree : SplitTree) (index : I64) : Widget :=
    match pane_at tree index {
        Option.none => ply_buffer_widget st,
        // THE PANE IS DESTRUCTURED ONCE. Reading it through four accessors is
        // four uses of one affine binder, because the checker attributes a
        // binder bound from a GENERIC constructor field with the constructor's
        // DECLARED field type (`A`) and not the scrutinee's instantiated one --
        // so `Option Pane`'s payload never picks up `Pane`'s `Copy` instance
        // (`plans/type-system/univalence.md`, "the affine walk cannot see a
        // match binder's real type"). One destructuring reads the binder once
        // and binds the four fields as ordinary locals.
        Option.some pane =>
            match pane {
                { selections, scroll, hscroll, doc, .. } =>
                    let sel : Selections :=
                        if I64.beq index (EditorState.focus_of st)
                        then EditorState.selections_of st
                        else selections in
                    let window : Pair I64 I64 :=
                        Pair.pair scroll hscroll in
                    let chosen : Option Document := ply_doc_by_index st doc in
                    ply_pane_doc_widget st chosen sel window
            }
    }

/// One pane's buffer, drawn from that PANE's caret and window.
///
/// `window` is `(scroll, hscroll)` -- the pane's own, which for the focused pane is
/// the state's because `pane_from_state` keeps them equal, and for any other pane is
/// whatever it was scrolled to. THE DOCUMENT WIDGET USED TO TAKE THE STATE'S WINDOW
/// for every pane, which made two views of one file share a window: scrolling one
/// moved the other.
def ply_pane_doc_widget (st : EditorState) (doc : Option Document) (sel : Selections)
    (window : Pair I64 I64) : Widget :=
    match doc {
        Option.none => Widget.column List.empty,
        Option.some document => ply_pane_rows st document sel window
    }

/// The rows themselves, once the pane has a document.
def ply_pane_rows (st : EditorState) (doc : Document) (sel : Selections)
    (window : Pair I64 I64) : Widget :=
    let shared := doc in
    let shared_window := window in
    let height : I64 := View.text_height (EditorState.rows_of st) in
    let width : I64 := View.text_width (EditorState.cols_of st) in
    let first : I64 :=
        ply_first_visible_from st shared
            (ply_window_line shared_window) in
    let left : I64 :=
        ply_left_col_from st shared
            (ply_window_col shared_window) in
    let rows : List RowView := View.rows shared first height in
    // THE ROW'S PALETTE IS RESOLVED ONCE PER FRAME, NOT PER ROW: every visible row
    // of one buffer is the same language, so the registry lookup happens here and
    // travels down. Before this it would have been one lookup per row per frame.
    let cfg : LanguageConfig := ply_lang_config_of st (ply_doc_lang shared) in
    Widget.column (ply_row_widgets cfg shared sel rows left width
        (Options.gutter_of (EditorState.options_of st)))

/// The `LanguageConfig` for a language: the `languages.toml` row when one claims it,
/// else the built-in `monad`/`text` pair.
///
/// THE FALLBACK IS SILENT AND TOTAL, which is what keeps an editor with no config
/// file working: `Highlight.config_for` answers `LanguageConfig.monad` for `monad`
/// and `text` for everything else, exactly as before `languages.toml` existed.
pub def ply_lang_config_of (st : EditorState) (lang : String) : LanguageConfig :=
    match EditorState.spec_for_language st lang {
        Option.none => Highlight.config_for lang,
        Option.some spec => Highlight.config_from spec
    }

/// The line half of a window pair.
def ply_window_line (w : Pair I64 I64) : I64 :=
    match w {
        Pair.pair line _col => line
    }

/// The column half of a window pair.
def ply_window_col (w : Pair I64 I64) : I64 :=
    match w {
        Pair.pair _line col => col
    }

/// The pane's buffer index. A local accessor because `Pane`'s field is not
/// exported to this module by name.
def pane_index (pane : Pane) : I64 :=
    match pane {
        { doc, .. } => doc
    }

/// The state's tree, or a one-pane tree for an unsplit editor -- the same lazy
/// construction `commands.mo` makes, kept here so the view never has to match on
/// the option twice.
def pane_tree_of (st : EditorState) : SplitTree :=
    match EditorState.split_of st {
        Option.some tree => tree,
        Option.none =>
            let doc : I64 := EditorState.active_of st in
            split_single doc (EditorState.selections_of st)
    }

/// The buffer at `index` in the state's list.
#[terminating]
def ply_doc_by_index (st : EditorState) (index : I64) : Option Document :=
    ply_nth_doc (EditorState.docs_of st) index

#[terminating]
def ply_nth_doc (docs : List Document) (i : I64) : Option Document :=
    match docs {
        List.empty => Option.none,
        List.cons one rest => if i < 1 then Option.some one else ply_nth_doc rest (i - 1)
    }

/// The buffer's rows as a column, or an empty column when there is no document.
def ply_buffer_widget (st : EditorState) : Widget :=
    match EditorState.active_doc st {
        Option.none => Widget.column List.empty,
        Option.some doc => ply_doc_widget st (Option.some doc) (EditorState.selections_of st)
    }

/// One document's rows, from `sel`, as a column.
def ply_doc_widget (st : EditorState) (doc : Option Document) (sel : Selections) : Widget :=
    match doc {
        Option.none => Widget.column List.empty,
        Option.none => Widget.column List.empty,
        Option.some doc =>
            // The document is read three times (the window, the rows,
            // the row widgets) and holds a history, so one handle
            // serves all three.
            let shared := doc in
            let height : I64 := View.text_height (EditorState.rows_of st) in
            let width : I64 := View.text_width (EditorState.cols_of st) in
            let first : I64 := ply_first_visible st shared in
            let left : I64 := ply_left_col st shared in
            let rows : List RowView := View.rows shared first height in
            let cfg : LanguageConfig := ply_lang_config_of st (ply_doc_lang shared) in
            Widget.column (ply_row_widgets cfg shared sel rows left width
                (Options.gutter_of (EditorState.options_of st)))

    }

/// The picker frame: the buffer's own children, plus the dialog stacked over
/// them.
///
/// ONE STACK CHILD, NOT ONE PER PADDING REGION: `Widget.stack` renders every
/// child into the SAME area, so the dialog has to carry its own centering. A
/// stacked `padding` around the box would put the box's origin at the padding
/// offset with the full terminal as its width, which is how a dialog ends up
/// off-center on a wide terminal.
///
/// THE BUFFER STAYS UNDERNEATH. That is the whole difference from the old
/// full-body picker: the frame still shows where you are, and the dialog's
/// border makes clear that the keys go to it.
def ply_picker_dialog_children (st : EditorState) : List SizedWidget :=
    ply_dialog_overlay_children st (ply_picker_dialog st)

/// A dialog `box` stacked over the buffer, the status line under it -- THE ONE
/// OVERLAY MECHANISM.
///
/// EVERY DIALOG MODE COMES THROUGH HERE. The picker, the confirm, the hover and
/// the key guide each own only what goes INSIDE their box; the stacking, the
/// body area's sizing and the status row are this def's, so a fifth dialog is a
/// box and not a fourth copy of this arithmetic. The copies had already drifted
/// apart once -- the sizing was written three times and the body-area height was
/// rediscovered in each -- which is what a shared def prevents rather than
/// repairs.
///
/// THE DIALOG IS STACKED INSIDE THE BODY'S AREA, not appended as another column
/// row: a column child would sit BELOW the status line, off the bottom of the
/// frame. Stacking it over the body keeps the status line last and the dialog
/// over the text.
def ply_dialog_overlay_children (st : EditorState) (box : Widget) : List SizedWidget :=
    let stacked : Widget :=
        Widget.stack (List.cons (ply_body_widget st) (List.cons box List.empty)) in
    List.cons (ply_body_area st stacked) (List.cons (ply_status_row st) List.empty)

/// The confirm frame: the buffer, with the question in a dialog over it.
///
/// THE SAME SHAPE AS THE HOVER'S AND THE PICKER'S -- one overlay mechanism,
/// one set of sizing rules -- because a third hand-rolled box would be the
/// second mistake this phase exists to undo.
def ply_confirm_dialog_children (st : EditorState) (dialog : DialogModel) : List SizedWidget :=
    ply_dialog_overlay_children st (ply_confirm_dialog st dialog)

/// The confirm box: `tui`'s dialog frame, centered over the body.
///
/// IT IS SHORT, and `Dialog.frame_height` is what makes it so: the dialog takes
/// the height its own rows need (a title, a subtitle, two options and a footer)
/// rather than the share of the screen the picker asks for, so the buffer the
/// question is ABOUT stays visible behind it.
def ply_confirm_dialog (st : EditorState) (dialog : DialogModel) : Widget :=
    let shared := dialog in
    let rows : I64 := View.text_height (EditorState.rows_of st) in
    let cols : I64 := EditorState.cols_of st in
    // THE WIDTH IS THE HOVER'S -- `Dialog.frame_width` -- rather than the
    // picker's wide window: a question is a sentence, and a 100-column box
    // around two short options reads as a form.
    let frame_w : I64 := Dialog.frame_width cols in
    let width : I64 := Dialog.content_width frame_w in
    let body :=
        Dialog.body_rows width shared in
    let h : I64 :=
        Dialog.frame_height rows
            (Dialog.total_rows_rendered shared width
                (List.length body)) in
    let left : I64 := I64.div (cols - frame_w) 2 in
    let top : I64 := I64.div (rows - h) 2 in
    let right : I64 := cols - frame_w - left in
    let bottom : I64 := rows - h - top in
    padding left top right bottom
        (ply_opaque_box frame_w h
            (border_titled View.gutter_style BorderStyle.rounded " confirm "
                (padding 1 0 1 1
                    (Widget.column
                        (Dialog.rows width h shared body)))))

/// The hover frame: the buffer, with the hover's answer in a dialog over it.
///
/// THE SAME SHAPE AS THE PICKER'S DIALOG, and deliberately so: one overlay
/// mechanism, one set of sizing rules, one place the box's borders come from.
/// The difference is only what goes inside.
def ply_hover_dialog_children (st : EditorState) (dialog : DialogModel) : List SizedWidget :=
    ply_dialog_overlay_children st (ply_hover_dialog st dialog)

/// The hover's box: `tui`'s dialog frame, centered over the body.
///
/// THE LAYOUT IS THE COMPONENT'S, NOT THIS FILE'S. `Dialog.frame_width` /
/// `frame_height` size the box, `Dialog.content_width` gives the width its rows
/// are wrapped to, `Dialog.body_rows` wraps the answer and `Dialog.rows` lays
/// out title, body, options and footer. Before this, ply hand-rolled all of it
/// -- width, height, centering, padding, the overflow sentence -- and kept the
/// helpers twice each.
///
/// THE BODY AREA'S HEIGHT IS THE ONE LOCAL RULE. The dialog is stacked inside the
/// body child of the view's column, and that child is one status row shorter
/// than the terminal; sizing against the terminal put the box's last row one row
/// too low, where the column had already ended.
def ply_hover_dialog (st : EditorState) (dialog : DialogModel) : Widget :=
    // THE DIALOG IS READ THREE TIMES (the body rows, the height it needs, then
    // the layout), and a `DialogModel` holds an `InputState` -- neither `Copy`
    // nor cheap to duplicate -- so one `Shared` handle serves all three.
    let shared := dialog in
    let rows : I64 := View.text_height (EditorState.rows_of st) in
    let cols : I64 := EditorState.cols_of st in
    let frame_w : I64 := Dialog.frame_width cols in
    let width : I64 := Dialog.content_width frame_w in
    // `body` IS READ THREE TIMES TOO (its length, the height, then the layout),
    // and a widget list is not `Copy` -- so it is shared for the same reason the
    // dialog is.
    let body :=
        Dialog.body_rows width shared in
    let h : I64 :=
        Dialog.frame_height rows
            (Dialog.total_rows_rendered shared width
                (List.length body)) in
    let left : I64 := I64.div (cols - frame_w) 2 in
    let top : I64 := I64.div (rows - h) 2 in
    let right : I64 := cols - frame_w - left in
    let bottom : I64 := rows - h - top in
    padding left top right bottom
        (ply_opaque_box frame_w h
            (border_titled View.gutter_style BorderStyle.rounded " hover "
                (padding 1 0 1 1
                    (Widget.column
                        (Dialog.rows width h shared body)))))

// ── the stacked boxes are OPAQUE ──────────────────────────────────────────
//
// `Widget.stack` renders every child into the SAME rect and a child paints only the
// cells it has: `render_label` writes the characters of its string and touches nothing
// else. A box stacked over the buffer therefore leaves the buffer visible in every cell
// the box does not itself write -- and a `DialogModel`-backed box (`Dialog.rows`) is a
// column of labels inside a border, so it writes very little. All three leakages were
// visible in ONE frame: the interior's own padding column (the buffer's gutter digits
// down the left edge, inside the border), the cells past each short row (the code's
// tail, down the right edge), and every row below the footer (a screenful of text in
// the box's bottom half).

/// `box`'s frame, with its WHOLE INTERIOR painted -- the one way a stacked dialog
/// becomes opaque.
///
/// A FULL INTERIOR OF BLANKS GOES UNDER THE BOX, and the box's own children paint over
/// it. The frame is then drawn twice; that is harmless (the second pass writes the same
/// glyphs) and it is what makes an EMPTY interior safe. No per-row repair can do this:
/// the rows a box does not have are exactly the rows no per-row padding can reach, and
/// the interior's padding column is never painted by a row at all.
///
/// `Widget.blank` IS NOT THE FILLER. `render_with`'s `LeafWidget.blank` arm answers the
/// screen UNCHANGED -- transparent by design, which is the bug rather than the remedy --
/// so the filler is a `label` of spaces (`ply_dialog_filler`, which the picker already
/// used for the same reason).
///
/// THE GEOMETRY COMES FROM `width` AND `height`, the box's own, rather than from its
/// contents: a `LayoutSize` has not been resolved when the widget tree is built, so a
/// row cannot ask the layout how many cells it got.
def ply_opaque_box (width : I64) (height : I64) (box : Widget) : Widget :=
    // THE ONE-CELL INSET IS THE BORDER'S. A filler painted from the box's own corner
    // loses its first row and column to the frame drawn over it, and leaves the
    // interior's LAST row and column unpainted -- the buffer one cell in from the right
    // edge and along the bottom row. Inset, `width - 2` by `height - 2` covers the whole
    // interior, the border's padding included.
    let interior : Widget :=
        padding 1 1 1 1
            (Widget.column (ply_dialog_filler (width - 2) (height - 2) List.empty)) in
    Widget.stack (List.cons interior (List.cons box List.empty))

/// The picker as a centered, bordered box, as one widget.
///
/// THE SIZE IS COMPUTED FROM THE TERMINAL, because a `Widget` fills the rect it
/// is given and `render` cannot be told "this box wants 60 columns". So the
/// dialog chooses its own width and height here (a share of the screen,
/// clamped), centers itself with `center_rect_in`'s rule restated as padding,
/// and gives its children the box's interior.
def ply_picker_dialog (st : EditorState) : Widget :=
    // THE AVAILABLE HEIGHT IS THE BODY AREA'S, NOT THE TERMINAL'S. The dialog is
    // stacked inside the body child of the view's column, and that child is one
    // status row shorter than the terminal. Sizing against the terminal put the
    // box's last row one row too low, where the column had already ended -- so
    // the bottom edge was clipped and the buffer showed through under it.
    let rows : I64 := View.text_height (EditorState.rows_of st) in
    let cols : I64 := EditorState.cols_of st in
    let w : I64 := ply_dialog_width cols in
    let h : I64 := ply_dialog_height rows in
    let left : I64 := I64.div (cols - w) 2 in
    let top : I64 := I64.div (rows - h) 2 in
    let inner_w : I64 := if w < 3 then 1 else w - 2 in
    let inner_h : I64 := if h < 3 then 1 else h - 2 in
    // The odd cell of an integer halving goes to the RIGHT and the BOTTOM, so
    // the insets are stated from the four sides rather than assumed symmetric.
    let right : I64 := cols - w - left in
    let bottom : I64 := rows - h - top in
    padding left top right bottom
        (border_titled View.gutter_style BorderStyle.rounded " files "
            (Widget.column (ply_picker_box_children st inner_w inner_h)))

/// The dialog's width: a readable majority of the terminal.
///
/// A cap keeps a line of prose from stretching across a 4K terminal, the floor
/// keeps a path legible, and the final clamp keeps the whole thing inside a
/// narrow window (a dialog wider than the screen would be clipped on both
/// sides, which is worse than a full-width one).
def ply_dialog_width (cols : I64) : I64 :=
    let want : I64 := I64.div (I64.mul cols 4) 5 in
    let capped : I64 := if want > ply_dialog_max_width then ply_dialog_max_width else want in
    let floored : I64 := if capped < ply_dialog_min_width then ply_dialog_min_width else capped in
    if floored > cols then cols else floored

/// The dialog's height, likewise: most of the screen, at least a few rows,
/// never more than the terminal.
def ply_dialog_height (rows : I64) : I64 :=
    let want : I64 := I64.div (I64.mul rows 3) 4 in
    let capped : I64 := if want > ply_dialog_max_height then ply_dialog_max_height else want in
    let floored : I64 := if capped < ply_dialog_min_height then ply_dialog_min_height else capped in
    if floored > rows then rows else floored

def ply_dialog_max_width : I64 := 100
def ply_dialog_min_width : I64 := 20
def ply_dialog_max_height : I64 := 24
def ply_dialog_min_height : I64 := 5

/// The dialog's interior: the filter line, then the ranked candidates.
///
/// THE FILTER IS ITS OWN ROW. The old overlay put the filter on the status row
/// and the list in the body, so what you had typed and what it matched were
/// never on screen together in one place. A dialog has room for both, and the
/// query directly above its results is the layout every fuzzy finder uses.
def ply_picker_box_children (st : EditorState) (inner_w : I64) (inner_h : I64) : List SizedWidget :=
    let list_height : I64 := if inner_h < 2 then 1 else inner_h - 1 in
    let ranked :=
        Picker.rank (EditorState.picker_files_of st) (EditorState.picker_query_of st) in
    let count : I64 := List.length ranked in
    let selected : I64 := Picker.clamp_selected (EditorState.picker_selected_of st) count in
    let first : I64 := Picker.window_offset selected list_height count in
    let shown_rows :=
        Picker.take_from first list_height ranked in
    let shown : I64 := List.length shown_rows in
    let filter_row : SizedWidget :=
        sized (LayoutSize.fixed 1) (label (ply_pad_to (ply_picker_filter_text st count) inner_w)) in
    let candidate_rows : List SizedWidget :=
        ply_picker_rows inner_w shown_rows first selected List.empty in
    // THE REST OF THE INTERIOR IS PAINTED BLANK, which is what makes the
    // dialog opaque. A `Widget.column` paints only the children it has, so
    // without these filler rows the stack's lower layer -- the buffer -- showed
    // through the box's empty half.
    let filler : List SizedWidget := ply_dialog_filler inner_w (inner_h - 1 - shown) List.empty in
    List.append (List.cons filter_row candidate_rows) filler

/// `n` rows of `width` spaces: the dialog's own background.
#[terminating]
def ply_dialog_filler (width : I64) (n : I64) (acc : List SizedWidget) : List SizedWidget :=
    if n < 1
    then acc
    else ply_dialog_filler width (n - 1)
        (List.cons (sized (LayoutSize.fixed 1) (label (ply_spaces width))) acc)

/// A run of `n` spaces. `String.repeat` does not exist in the prelude, and a
/// dialog row is short, so this folds.
#[terminating]
def ply_spaces (n : I64) : String := ply_spaces_go n ""

#[terminating]
def ply_spaces_go (n : I64) (acc : String) : String :=
    if n < 1 then acc else ply_spaces_go (n - 1) (String.concat acc " ")

/// `s` padded with spaces to `width` COLUMNS (not bytes), so a row that fills
/// the dialog's width also erases what the layer underneath had there.
def ply_pad_to (s : String) (width : I64) : String :=
    let used : I64 := Text.width s in
    if used >= width then s else String.concat s (ply_spaces (width - used))

/// The filter line's text: a prompt, what has been typed, and the match count.
///
/// ONE `label` RATHER THAN THREE SEGMENTS, because the row is padded to the
/// box's width to keep the dialog opaque; building segments and then padding
/// would need a width-aware segment walk for no gain. The caret is a literal
/// space -- there is no cell to reverse in a padded label, and the dialog's own
/// border already shows where the keys go.
def ply_picker_filter_text (st : EditorState) (count : I64) : String :=
    String.concat "> " (String.concat (EditorState.picker_query_of st)
        (String.concat "    " (String.concat (I64.to_string count) " matches")))

/// The candidate rows, one `Widget.row` each with the highlighted one
/// reversed.
///
/// `at` CARRIES THE ABSOLUTE ROW INDEX, because the window starts at `first`
/// and the highlight names a position in the WHOLE ranked list -- comparing
/// the window-relative index would reverse the wrong row whenever the window
/// has scrolled. Each step consumes one row, so `at` advances with it.
#[partial]
def ply_picker_rows (width : I64) (rows : List String) (at : I64) (selected : I64)
    (acc : List SizedWidget) : List SizedWidget :=
    match rows {
        List.empty => List.reverse acc,
        List.cons one rest =>
            ply_picker_rows width rest (at + 1) selected
                (List.cons (ply_picker_row width one at selected) acc)
    }

/// One candidate row: a marker for the highlighted one, then the path, PADDED
/// to the box's width.
///
/// THE PADDING IS WHAT MAKES THE DIALOG OPAQUE. A row whose text stops short of
/// the box's edge would leave the cells past it untouched, and the stack's lower
/// layer -- the buffer -- would show through in those columns.
def ply_picker_row (width : I64) (path : String) (index : I64) (selected : I64) : SizedWidget :=
    let here : Bool := I64.beq index selected in
    let marker : String := if here then "> " else "  " in
    let style : TextStyle := if here then View.caret_style else style_default in
    sized (LayoutSize.fixed 1)
        (with_style style (label (ply_pad_to (String.concat marker path) width)))

/// The status line's row widget: one row, the whole width, the status
/// segments.
def ply_status_row (st : EditorState) : SizedWidget :=
    sized (LayoutSize.fixed 1) (spans (View.status_segments st))

/// The rows' widgets: one `Widget.row` per visible line, gutter fixed
/// and text filling. `layout_row` gives the text every column past the
/// gutter, and `render_spans` clips whatever runs past it -- a line
/// wider than the viewport is the renderer's case, not the view's.
#[partial]
def ply_row_widgets (cfg : LanguageConfig) (doc : Document) (sel : Selections)
    (rows : List RowView) (left : I64) (width : I64) (gutter : Bool)
    : List SizedWidget :=
    ply_row_widgets_go cfg (doc) sel rows left width gutter

#[terminating rows]
def ply_row_widgets_go (cfg : LanguageConfig) (doc : Document) (sel : Selections)
    (rows : List RowView) (left : I64) (width : I64) (gutter : Bool)
    : List SizedWidget :=
    // THE CARET IS READ ONCE PER ROW AND ONCE FOR THE REST (two reads of an
    // affine payload), so one `Shared` handle serves the whole recursion -- the
    // same remedy `ply_merge_selections` takes for the same reason.
    let shared := sel in
    // THE DOCUMENT IS READ TWICE (this row's widget and the recursion's), and a
    // `Document` is not `Copy`, so one alias serves both -- the same remedy the
    // caret above takes.
    let doc2 := doc in
    match rows {
        List.empty => List.empty,
        List.cons one rest =>
            List.cons (ply_row_widget cfg doc2 shared one left width gutter)
                (ply_row_widgets_go cfg doc2 shared rest left width gutter)
    }

/// One row's widget: the gutter label and the styled text side by side.
///
/// THE TEXT IS PAINTED THROUGH THE HORIZONTAL WINDOW (`left` .. `left +
/// width`): the segments are built at their ABSOLUTE columns -- highlight,
/// selection backgrounds and the caret's reversed cell all land where the
/// byte offsets say -- and then cut to the visible slice. Cutting after
/// styling is what keeps the caret correct for free: no hardware cursor
/// has to be moved, because the caret is a reversed cell inside this grid.
def ply_row_widget (cfg : LanguageConfig) (doc : Document) (sel : Selections)
    (row : RowView) (left : I64) (width : I64) (gutter_on : Bool) : SizedWidget :=
    // TWO READS OF THE DOCUMENT (the text segments and the row's diagnostics),
    // and a `Document` is not `Copy`, so one handle serves both -- the same
    // remedy `rows` and `row_segments` take for the same reason.
    let shared := doc in
    // THE GUTTER MARK IS PER ROW, so it is computed here rather than in
    // `View.gutter_label` (which stays a pure line-number formatter, and whose
    // tests pin it).
    //
    // IT FILTERS THE ROW'S OWN DIAGNOSTICS rather than walking the document's
    // whole list, so a file with a hundred server diagnostics does not pay a
    // hundred comparisons per visible row per frame.
    let mark : I64 := ply_row_severity (ply_row_diags (Document.diagnostics_of shared) row) row in
    // THE GUTTER'S CELLS ARE RESERVED WHETHER OR NOT IT IS PAINTED, because the
    // horizontal scroll, the click geometry and `View.text_width` all measure the
    // text area from the gutter's edge -- turning it off moves nothing, which is
    // what keeps `[options] gutter = false` from shifting every caret's column.
    // The labels become blanks; the width stays.
    let gutter_text : String :=
        if gutter_on
        then View.gutter_label_with_mark row.line mark
        else ply_spaces View.gutter_width in
    let gutter : SizedWidget :=
        sized (LayoutSize.fixed View.gutter_width)
            (with_style View.gutter_style (label gutter_text)) in

    let text : SizedWidget :=
        sized (LayoutSize.fill 1)
            (spans (ply_windowed_segments cfg shared sel row left width)) in
    sized (LayoutSize.fixed 1) (Widget.row (List.cons gutter (List.cons text List.empty)))

/// The row's segments cut to the horizontal window. A `left` of 0 with a
/// line that fits is the identity: `Text.slice_spans` answers the same
/// segments, so the common case pays one walk and nothing else.
def ply_windowed_segments (cfg : LanguageConfig) (doc : Document) (sel : Selections)
    (row : RowView) (left : I64) (width : I64) : List TextSegment :=
    let segs : List TextSegment := View.row_segments cfg doc sel row in
    if left < 1
    then Text.slice_spans segs 0 width
    else match ply_window row.text left width {
        Pair.pair lo hi => Text.slice_spans segs lo hi
    }

// ── the key guide's frame (which-key, Phase 1) ────────────────────────────

/// The guide frame: the buffer, with the continuation table in a box over it.
///
/// THE SAME OVERLAY AS EVERY OTHER DIALOG (`ply_dialog_overlay_children`), which
/// is the reason that def exists: this is the fourth box, and it contributes only
/// its contents.
def ply_help_dialog_children (st : EditorState) (dialog : DialogModel) : List SizedWidget :=
    ply_dialog_overlay_children st (ply_help_dialog st dialog)

/// The guide's box: `tui`'s dialog frame, centered over the body, sized to the
/// rows it has.
///
/// `Dialog.frame_height` TAKES THE HEIGHT ITS ROWS NEED, the rule the confirm box
/// follows and for the same reason: a box that claimed a share of the screen would
/// hide the buffer behind a table of five short rows. A long table still scrolls
/// inside that height, and the box grows only as far as it must.
def ply_help_dialog (st : EditorState) (dialog : DialogModel) : Widget :=
    // THE DIALOG IS READ THREE TIMES (its body, the height it needs, then the
    // layout) and holds an `InputState`, so one handle serves all three.
    let shared := dialog in
    let rows : I64 := View.text_height (EditorState.rows_of st) in
    let cols : I64 := EditorState.cols_of st in
    let frame_w : I64 := Dialog.frame_width cols in
    let width : I64 := Dialog.content_width frame_w in
    let body :=
        Dialog.body_rows width shared in
    let h : I64 :=
        Dialog.frame_height rows
            (Dialog.total_rows_rendered shared width
                (List.length body)) in
    let left : I64 := I64.div (cols - frame_w) 2 in
    let top : I64 := I64.div (rows - h) 2 in
    let right : I64 := cols - frame_w - left in
    let bottom : I64 := rows - h - top in
    padding left top right bottom
        (ply_opaque_box frame_w h
            (border_titled View.gutter_style BorderStyle.rounded " keys "
                (padding 1 0 1 1
                    (Widget.column
                        (Dialog.rows width h shared body)))))

/// The continuations of `from`, read from the live binding table.
///
/// THE PREFIX IS A SPELLING, NOT A KEY SEQUENCE, because that is what `Mode.help`
/// carries (a `Copy` scalar). `Keymap.continuations` needs the sequence, so it is
/// recovered through the same grammar a `config.toml` row uses. A spelling that
/// parses to nothing lists the WHOLE normal table, which is a useful answer for a
/// guide opened without a chord (`?` at rest) and better than an empty box.
def guide_rows (st : EditorState) (from : String) : List Continuation :=
    Keymap.continuations (EditorState.bindings_of st) "normal" (guide_prefix_keys from)

/// The keys a guide title names, or the empty sequence.
def guide_prefix_keys (from : String) : List Key :=
    match Config.parse_key_spec from {
        Option.none => List.empty,
        Option.some ks => ks
    }

// ── the buffer browser's frame (Phase 2) ──────────────────────────────────

/// The browser frame: the buffer, with the buffer list in a box over it.
def ply_browser_dialog_children (st : EditorState) (query : String) (selected : I64)
    : List SizedWidget :=
    ply_dialog_overlay_children st (ply_browser_dialog st query selected)

/// The browser's box, sized and centered by the picker's own rules.
///
/// THE SAME GEOMETRY AS THE FILE PICKER, deliberately: the two are the same
/// interaction over different lists, and a user who has used one should not have to
/// relearn where the other's box sits or how its filter row reads.
def ply_browser_dialog (st : EditorState) (query : String) (selected : I64) : Widget :=
    let rows : I64 := View.text_height (EditorState.rows_of st) in
    let cols : I64 := EditorState.cols_of st in
    let w : I64 := ply_dialog_width cols in
    let h : I64 := ply_dialog_height rows in
    let left : I64 := I64.div (cols - w) 2 in
    let top : I64 := I64.div (rows - h) 2 in
    let inner_w : I64 := if w < 3 then 1 else w - 2 in
    let inner_h : I64 := if h < 3 then 1 else h - 2 in
    let right : I64 := cols - w - left in
    let bottom : I64 := rows - h - top in
    padding left top right bottom
        (border_titled View.gutter_style BorderStyle.rounded " buffers "
            (Widget.column (ply_browser_box_children st query selected inner_w inner_h)))

/// The browser's interior: the filter line, then the ranked buffers.
///
/// THE FILTER ROW CARRIES THE MATCH COUNT, the picker's `3/17` rule and for the same
/// reason: a filter that hides everything says so on the row being typed on, rather
/// than by an empty list the user has to interpret.
def ply_browser_box_children (st : EditorState) (query : String) (selected : I64)
    (inner_w : I64) (inner_h : I64) : List SizedWidget :=
    let list_height : I64 := if inner_h < 2 then 1 else inner_h - 1 in
    let ranked := (browser_rows_of st query) in

    let total : I64 := EditorState.doc_count st in
    let count : I64 := List.length ranked in
    let sel : I64 := Picker.clamp_selected selected count in
    let first : I64 := Picker.window_offset sel list_height count in
    let shown :=
        Picker.window_of first list_height ranked in
    let filter_row : SizedWidget :=
        sized (LayoutSize.fixed 1)
            (label (ply_pad_to (ply_browser_filter_text query count total) inner_w)) in
    let entry_rows : List SizedWidget :=
        ply_browser_rows inner_w shown first sel List.empty in
    let drawn : I64 := List.length shown in
    let filler : List SizedWidget := ply_dialog_filler inner_w (inner_h - 1 - drawn) List.empty in
    List.append (List.cons filter_row entry_rows) filler

/// The filter line: the prompt, the filter, and how many buffers it matched.
def ply_browser_filter_text (query : String) (matched : I64) (total : I64) : String :=
    String.concat "> "
        (String.concat query
            (String.concat "    "
                (String.concat (I64.to_string matched)
                    (String.concat "/" (String.concat (I64.to_string total) " buffers")))))

/// The buffer rows, one `Widget.row` each, the highlighted one reversed.
///
/// `at` IS THE ABSOLUTE ROW INDEX and the highlight is a position in the WHOLE ranked
/// list, so comparing against `at` (rather than a position in the window) is what
/// keeps the reversed row on the right buffer after the window scrolls.
#[terminating]
def ply_browser_rows (width : I64) (entries : List BufferEntry) (at : I64) (selected : I64)
    (acc : List SizedWidget) : List SizedWidget :=
    match entries {
        List.empty => List.reverse acc,
        List.cons one rest =>
            ply_browser_rows width rest (at + 1) selected
                (List.cons (ply_browser_row width (BufferEntry.name_of one) at selected) acc)
    }

/// One buffer row, with the picker's `> ` marker and highlight on the selected line.
///
/// THE MARKER AND THE STYLE ARE THE PICKER'S (`ply_picker_row`), because the two are
/// the same interaction over different lists: a highlighted row must not look like a
/// different kind of thing depending on which box is up.
def ply_browser_row (width : I64) (name : String) (index : I64) (selected : I64) : SizedWidget :=
    let here : Bool := I64.beq index selected in
    let marker : String := if here then "> " else "  " in
    let style : TextStyle := if here then View.caret_style else style_default in
    sized (LayoutSize.fixed 1)
        (with_style style (label (ply_pad_to (String.concat marker name) width)))

/// The ranked browser rows for `query` -- `commands.mo`'s `browser_rows`, restated
/// here because `view.mo` cannot import `commands.mo` (`commands` imports `view`
/// for `ply_pane_direction`, and the Rust host refuses the cycle).
///
/// IT IS TWO CALLS, not a second implementation: `Browser.rank` is the ranking and
/// `EditorState.buffer_entries` is the rows, so this def adds no rule -- it only
/// spells the composition.
def browser_rows_of (st : EditorState) (query : String) : List BufferEntry :=
    Browser.rank (EditorState.buffer_entries st) query

// ── the completion box's frame (Phase 4) ──────────────────────────────────

/// The completion frame: the buffer, with the box under the caret's row.
def ply_completion_dialog_children (st : EditorState) (selected : I64) : List SizedWidget :=
    ply_dialog_overlay_children st (ply_completion_dialog st selected)

/// The box, placed at the caret rather than centered.
///
/// WHERE IT GOES IS THE WHOLE DESIGN DECISION. Every other dialog is centered because
/// it is about the whole frame; a completion is about the word under the caret, so a
/// centered box would sit nowhere near the text being completed and the eye would have
/// to travel. It is placed one row BELOW the caret's row (so it never covers the word
/// it describes) and at the caret's column, both clamped to the frame.
///
/// THE HEIGHT IS BOUNDED BY THE ROOM UNDER THE CARET. A box that ran off the bottom
/// would be unreachable; when there is little room below, it is shortened and scrolls
/// -- which is what `Picker.window_offset` is for.
def ply_completion_dialog (st : EditorState) (selected : I64) : Widget :=
    let rows : I64 := View.text_height (EditorState.rows_of st) in
    let cols : I64 := EditorState.cols_of st in
    let live := completion_rows st in
    let count : I64 := List.length live in
    let sel : I64 := Picker.clamp_selected selected count in
    // THE WIDTH IS THE WIDEST ROW plus the border, capped at the frame: a short list
    // of short names gets a small box rather than a screen-wide frame with two words
    // in it.
    let content_w : I64 := ply_completion_width live 0 cols in
    let box_w : I64 := content_w + 2 in
    let anchor_row : I64 := ply_caret_row st in
    let room : I64 := rows - anchor_row - 1 in
    let box_h : I64 := ply_completion_height count room in
    let left : I64 := ply_clamp (ply_caret_col_screen st) 0 (if cols < box_w then 0 else cols - box_w) in
    let top : I64 := ply_clamp (anchor_row + 1) 0 (if rows < box_h then 0 else rows - box_h) in
    let right : I64 := if cols < (left + box_w) then 0 else cols - left - box_w in
    let bottom : I64 := if rows < (top + box_h) then 0 else rows - top - box_h in
    padding left top right bottom
        (border_titled View.gutter_style BorderStyle.rounded ""
            (Widget.column (ply_completion_rows (box_w - 2) live
                (Picker.window_offset sel (box_h - 2) count) sel List.empty)))

/// The rows the box offers: the session's completions.
///
/// THE SESSION IS THE ONE TRUTH about what the server said, so the box reads it rather
/// than keeping a copy; `Mode.complete` carries only the highlight.
def completion_rows (st : EditorState) : List LspCompletion :=
    match EditorState.lsp_session_of st {
        Option.none => List.empty,
        Option.some session => LspSession.completions_of session
    }

/// The widest row's width, capped at `limit` so the box can never exceed the frame.
#[terminating]
def ply_completion_width (rows : List LspCompletion) (best : I64) (limit : I64) : I64 :=
    match rows {
        List.empty => if best > limit then limit else best,
        List.cons one rest =>
            let w : I64 := String.length (LspCompletion.label_of one) + ply_completion_detail_len one in
            ply_completion_width rest (if w > best then w else best) limit
    }

/// How much room a row's `detail` adds: four, when the server said anything.
///
/// THE ROW IS `label    detail`, so a listed detail costs its own width plus the gap.
/// An item with no detail costs nothing, which is what keeps a bare list of names from
/// being padded out to a guess.
def ply_completion_detail_len (item : LspCompletion) : I64 :=
    if String.is_empty (LspCompletion.detail_of item) then 0 else 4

/// The box's height: as many rows as it has, plus the border, clamped to `room`.
///
/// A MINIMUM OF THREE (one row and two borders) so an empty answer still has a
/// drawable frame; the box never opens empty (`completion_box_if_any`), but a resize
/// between the open and the paint can leave one row of room.
def ply_completion_height (count : I64) (room : I64) : I64 :=
    let want : I64 := count + 2 in
    let capped : I64 := if want > room then room else want in
    if capped < 3 then 3 else capped

/// The caret's row in the text area -- the box's anchor.
///
/// THE LINE NUMBER OFFSET BY THE VERTICAL SCROLL, which is what makes it a SCREEN row
/// rather than a buffer row: a completion box placed at a buffer row would drift off
/// the frame as soon as the user scrolled. `ply_primary_head` and `Rope.line_of` are
/// the same pair the horizontal clamp uses, so the two coordinates agree.
///
/// A COLUMN LEFT UNMEASURED IS BETTER THAN A WRONG ONE: with no document the answer is
/// row 0, where the box is harmless.
def ply_caret_row (st : EditorState) : I64 :=
    match EditorState.active_doc st {
        Option.none => 0,
        Option.some doc => ply_caret_row_of st doc
    }

/// The row, once a document exists.
def ply_caret_row_of (st : EditorState) (doc : Document) : I64 :=
    let head : I64 := ply_primary_head st in
    let line : I64 := Rope.line_of (ply_doc_rope doc) head in
    let scrolled : I64 := line - EditorState.scroll_of st in
    if scrolled < 0 then 0 else scrolled

/// The caret's COLUMN on screen: its display column less the horizontal window.
///
/// THE SAME `Text.col_of_byte` BRIDGE the row builder uses, so the box lines up with
/// the glyph the caret is drawn under rather than with its byte offset.
def ply_caret_col_screen (st : EditorState) : I64 :=
    match EditorState.active_doc st {
        Option.none => 0,
        Option.some doc => ply_caret_col_screen_of st doc
    }

/// The column, once a document exists.
def ply_caret_col_screen_of (st : EditorState) (doc : Document) : I64 :=
    // THE DOCUMENT IS READ TWICE (its caret column, its left clamp) and a `Document`
    // is not `Copy`.
    let shared := doc in
    let col : I64 := ply_caret_col st shared in
    let left : I64 := ply_left_col st shared in
    let on_screen : I64 := col - left in
    if on_screen < 0 then 0 else on_screen

/// `n`, clamped into `[lo, hi]`.
pub def ply_clamp (n : I64) (lo : I64) (hi : I64) : I64 :=
    if n < lo then lo else if hi < n then hi else n

/// The box's rows: `label   detail`, the highlighted one marked and reversed.
///
/// THE MARKER AND THE STYLE ARE THE BROWSER'S (`ply_browser_row`), so a highlighted
/// row looks the same whichever box is up.
///
/// `at` IS THE ABSOLUTE ROW INDEX and `selected` a position in the WHOLE list, so the
/// comparison keeps the highlight on the right item after the window scrolls.
///
/// AN ITEM WITH NO USABLE TEXT (see `LspCompletion.inserting`) IS DRAWN GRAYED: it can
/// be read but not accepted, and showing it the same as the others would let a user
/// Enter on a row that does nothing.
#[terminating]
def ply_completion_rows (width : I64) (rows : List LspCompletion) (at : I64) (selected : I64)
    (acc : List SizedWidget) : List SizedWidget :=
    match rows {
        List.empty => List.reverse acc,
        List.cons one rest =>
            ply_completion_rows width rest (at + 1) selected
                (List.cons (ply_completion_row width one at selected) acc)
    }

/// One row.
def ply_completion_row (width : I64) (item : LspCompletion) (index : I64) (selected : I64)
    : SizedWidget :=
    let here : Bool := I64.beq index selected in
    let marker : String := if here then "> " else "  " in
    let body : String := ply_completion_line width item in
    let styled : Widget :=
        if here
        then with_style View.caret_style (label (ply_pad_to (String.concat marker body) width))
        else if LspCompletion.inserting_of item
        then label (ply_pad_to (String.concat marker body) width)
        else with_style View.gutter_style (label (ply_pad_to (String.concat marker body) width)) in
    sized (LayoutSize.fixed 1) styled

/// A row's text: the label, then the server's detail when there is one.
///
/// THE DETAIL IS TRUNCATED TO FIT, because the box is sized to the widest LABEL and a
/// long doc string would otherwise be clipped mid-word by the frame anyway -- doing it
/// here means the row builder pads a known width rather than relying on the clip.
def ply_completion_line (width : I64) (item : LspCompletion) : String :=
    let label : String := LspCompletion.label_of item in
    let detail : String := LspCompletion.detail_of item in
    if String.is_empty detail
    then label
    else
        let room : I64 := width - String.length label - 4 in
        if room < 4
        then label
        else String.concat label (String.concat "    " (ply_take_chars room detail))

/// The first `n` bytes of `s` (a detail line is display text and truncating a byte
/// short is invisible where it is used).
def ply_take_chars (n : I64) (s : String) : String :=
    if String.length s <= n then s else String.slice s 0 n
