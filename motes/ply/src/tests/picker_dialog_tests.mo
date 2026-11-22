// The picker's two shape changes: the listing WALKS, and the picker is a
// DIALOG over the buffer.
//
// BOTH ARE USER-VISIBLE REGRESSIONS, which is why they are pinned here rather
// than left to a manual run. The one-level listing meant a file that was not at
// the top of the tree could not be found at all -- no ranking fixes an absent
// candidate -- and the picker that replaced the body left its text on screen,
// because a forced frame diffed against a blank baseline.
//
// The walk tests run against THIS REPOSITORY, which is the only tree guaranteed
// to be there. They are written to assert properties the tree cannot plausibly
// lose (a nested file is found, its path is relative, the budget is honoured)
// rather than an exact listing, which would break on every commit.

use init::shared {Shared}
use lib::commands {ply_walk, ply_walk_skip, ply_relative, ply_walk_max_depth,
    ply_walk_max_files}
use lib::model {Document, Document.of_text, EditorState, EditorState.init,
    EditorState.with_mode, EditorState.with_picker_files}
use lib::types {Mode}
use lib::view {View.view, ply_dialog_width, ply_dialog_height}
use tui::types {Screen, Cell}
use tui::core {mk_screen, mk_rect, screen_get_cell}
use tui::render {render}

// ── The recursive walk ───────────────────────────────────────────────────

/// The fixture tree the walk tests use, relative to the repository root.
def tree : String := "motes/ply/src/tests/fixtures/tree"

/// The fixture tree's files, as the picker would list them.
def walk_tree (depth : I64) (budget : I64) : IO (List String) :=
    ply_walk tree tree depth budget

/// A FILE THAT IS NOT AT THE TOP OF THE TREE IS FOUND. This is the whole bug:
/// `src/deep/nested/leaf.mo` is three directories down, and a one-level listing
/// offered only `top.mo` and `src`.
#[test]
def test_the_walk_finds_a_file_three_directories_down : IO Bool := do {
    let files <- walk_tree ply_walk_max_depth ply_walk_max_files;
    IO.pure (any_path (fn (p : String) => p == "src/deep/nested/leaf.mo") files)
}

/// Every candidate is spelled RELATIVE to the walk root, so a path is something
/// the user can type and the filter can match on its tail. An absolute path
/// would make every row start with the same prefix.
#[test]
def test_walk_candidates_are_relative : IO Bool := do {
    let files <- walk_tree ply_walk_max_depth ply_walk_max_files;
    let shared : Shared (List String) := Shared.of files;
    IO.pure (Bool.and (any_path (fn (p : String) => p == "top.mo") (Shared.get shared))
        (Bool.not (any_path (fn (p : String) => String.starts_with tree p) (Shared.get shared))))
}

/// Version-control and build output are skipped: a picker over a repository
/// must not offer `.git/`'s internals, and a dependency tree must not fill the
/// budget. The fixture has a `target/` holding one file, and it must not appear.
#[test]
def test_the_walk_skips_vcs_and_build_dirs : IO Bool := do {
    let files <- walk_tree ply_walk_max_depth ply_walk_max_files;
    IO.pure (Bool.not (any_path (fn (p : String) => String.starts_with "target/" p) files))
}

/// The skip list is exactly the directories it names, and a lookalike is not
/// skipped: `targets/` is an ordinary directory a user may well want.
#[test]
def test_the_skip_list_is_exact : Bool :=
    Bool.and (ply_walk_skip ".git")
        (Bool.and (ply_walk_skip "target-rust")
            (Bool.and (Bool.not (ply_walk_skip "targets"))
                (Bool.not (ply_walk_skip "myfile.mo"))))

/// A depth of 0 lists only the root's own files, so the bound is real rather
/// than decorative.
#[test]
def test_a_zero_depth_walk_stays_at_the_root : IO Bool := do {
    let files <- walk_tree 0 ply_walk_max_files;
    let shared : Shared (List String) := Shared.of files;
    IO.pure (Bool.and (any_path (fn (p : String) => p == "top.mo") (Shared.get shared))
        (Bool.not (any_path (fn (p : String) => String.starts_with "src/" p) (Shared.get shared))))
}

/// The budget bounds the result: a walk asked for one file answers at most one.
#[test]
def test_the_budget_bounds_the_result : IO Bool := do {
    let files <- walk_tree ply_walk_max_depth 1;
    IO.pure (List.length files <= 1)
}

/// `ply_relative` drops a `.` root (so candidates read `src/main.mo`, not
/// `./src/main.mo`) and strips a real root's prefix; a path that does not have
/// the prefix is left alone.
#[test]
def test_ply_relative : Bool :=
    Bool.and (ply_relative "." "src/main.mo" == "src/main.mo")
        (Bool.and (ply_relative "motes" "motes/ply/src/main.mo" == "ply/src/main.mo")
            (ply_relative "motes" "other/x.mo" == "other/x.mo"))

// ── The dialog ───────────────────────────────────────────────────────────

/// The dialog has a BORDER, and its corners are at the box's own edges. A
/// missing corner is what a clipped dialog looks like.
#[test]
def test_the_dialog_is_a_bordered_box : Bool :=
    let screen : Screen := render_picker 24 80 in
    let shared : Shared Screen := Shared.of screen in
    // THE CORNERS ARE FOUND, NOT ASSUMED: `dialog_top`/`dialog_bottom` search
    // for the border glyphs, so this test fails if the box is misplaced or
    // clipped rather than merely if it moved.
    match dialog_bounds shared 24 80 {
        dialog_bounds_at top bottom left right =>
            Bool.and (cell_is shared top left "╭")
                (Bool.and (cell_is shared bottom left "╰")
                    (cell_is shared bottom right "╯"))
    }

/// THE DIALOG IS OPAQUE: every cell inside the border is painted, so the buffer
/// underneath cannot show through. Row 10 is below the three candidates and
/// above the bottom border, so it is blank in the dialog -- and it must be a
/// SPACE that the dialog painted, not the buffer's text.
#[test]
def test_the_dialog_paints_over_the_buffer : Bool :=
    let screen : Screen := render_picker 24 80 in
    let shared : Shared Screen := Shared.of screen in
    Bool.and (cell_is shared 10 10 " ") (cell_is shared 10 40 " ")

/// The buffer still shows ABOVE the dialog: the picker is an overlay, not a
/// replacement for the frame.
#[test]
def test_the_buffer_shows_around_the_dialog : Bool :=
    let screen : Screen := render_picker 24 80 in
    let shared : Shared Screen := Shared.of screen in
    cell_is shared 0 3 "1"

/// The status line stays the last row, so the dialog does not push it off the
/// frame.
#[test]
def test_the_status_line_is_still_the_last_row : Bool :=
    let screen : Screen := render_picker 24 80 in
    let shared : Shared Screen := Shared.of screen in
    cell_is shared 23 0 "p"

/// The dialog is CENTERED: its left and right margins differ by at most one
/// column (integer halving), and both are positive on a wide terminal.
#[test]
def test_the_dialog_is_centered : Bool :=
    let screen : Screen := render_picker 24 80 in
    let shared : Shared Screen := Shared.of screen in
    match dialog_bounds shared 24 80 {
        dialog_bounds_at _top _bottom left right =>
            // `left` and `right` are COLUMNS; the margins are what is left
            // over on each side. Integer halving puts the odd cell on one, so
            // the two differ by at most one.
            let left_margin : I64 := left in
            let right_margin : I64 := I64.sub (I64.sub 80 1) right in
            Bool.and (left_margin > 0)
                (Bool.and (right_margin > 0)
                    (Bool.and (I64.lt (I64.sub left_margin right_margin) 2)
                        (I64.lt (I64.sub right_margin left_margin) 2)))
    }

/// A NARROW TERMINAL GETS A DIALOG THAT FITS: the width never exceeds the
/// columns, so nothing is clipped off both sides.
#[test]
def test_a_narrow_terminal_gets_a_fitting_dialog : Bool :=
    Bool.and (ply_dialog_width 20 <= 20) (Bool.and (ply_dialog_width 1 <= 1) (ply_dialog_width 200 <= 100))

/// The height likewise: never more than the terminal, never less than a few
/// rows.
#[test]
def test_the_dialog_height_bounds_hold : Bool :=
    Bool.and (ply_dialog_height 40 <= 24) (Bool.and (ply_dialog_height 6 >= 5) (ply_dialog_height 2 <= 2))

// ── Fixtures ─────────────────────────────────────────────────────────────

/// A picker state over a document of 20 numbered lines and three candidates.
def picker_state : EditorState :=
    let doc : Document := Document.of_text picker_body in
    let files : List String :=
        ["std/src/process.mo", "motes/ply/src/main.mo", "motes/ply/src/picker.mo"] in
    EditorState.with_mode
        (EditorState.with_picker_files (EditorState.init doc 24 80) "." files)
        (Mode.picker "p" 1)

/// Twenty numbered lines, so the buffer's rows are recognisable under the
/// dialog (`1`, `2`, ... in the gutter).
def picker_body : String :=
    "one\ntwo\nthree\nfour\nfive\nsix\nseven\neight\nnine\nten\neleven\ntwelve\nthirteen\nfourteen\nfifteen\nsixteen\nseventeen\neighteen\nnineteen\ntwenty\n"

/// The picker rendered at `rows`x`cols`.
def render_picker (rows : I64) (cols : I64) : Screen :=
    render (View.view picker_state) (mk_rect 0 0 cols rows) (mk_screen rows cols)

/// Whether any path satisfies `pred`. The prelude has no `List.any`, so this

/// Whether any path satisfies `pred`. The prelude has no `List.any`, so this
/// suite carries its own rather than growing the prelude for a test.
#[terminating]
def any_path (pred : String -> Bool) (files : List String) : Bool :=
    match files {
        List.empty => false,
        List.cons one rest => if pred one then true else any_path pred rest
    }

/// The char at `(row, col)`, or `"?"` when out of range.
def cell_char (screen : Shared Screen) (row : I64) (col : I64) : String :=
    match screen_get_cell (Shared.get screen) row col {
        Option.some c => c.char,
        Option.none => "?"
    }

/// The char at `(row, col)` equals `ch`.
def cell_is (screen : Shared Screen) (row : I64) (col : I64) (ch : String) : Bool :=
    cell_char screen row col == ch

/// The dialog's four edges: the top row and its left/right columns, and the
/// bottom row. A single-constructor `type`, not a struct: a struct constructor
/// bound by a `let` inside a `match` arm emitted an undefined symbol at codegen.
pub type DialogBounds {
    dialog_bounds_at (top : I64) (bottom : I64) (left : I64) (right : I64)
}

/// The column of the first `ch` at or after `from` on `row`, or -1.
#[terminating]
def first_of (screen : Shared Screen) (row : I64) (from : I64) (cols : I64) (ch : String) : I64 :=
    if from >= cols
    then 0 - 1
    else if cell_char screen row from == ch then from else first_of screen row (from + 1) cols ch

/// The row holding the top border, or -1. Each row is scanned across its whole
/// width, so the box's horizontal position is not assumed.
#[terminating]
def find_top (screen : Shared Screen) (row : I64) (rows : I64) (cols : I64) : I64 :=
    if row >= rows
    then 0 - 1
    else if first_of screen row 0 cols "\u{256d}" >= 0
    then row
    else find_top screen (row + 1) rows cols

/// The row holding the bottom border, searching up from the last row.
#[terminating]
def find_bottom (screen : Shared Screen) (row : I64) (cols : I64) : I64 :=
    if row < 0
    then 0 - 1
    else if first_of screen row 0 cols "\u{2570}" >= 0
    then row
    else find_bottom screen (row - 1) cols

/// The dialog's bounds, found by scanning: the top edge's row and column, the
/// bottom edge's row, and the right edge's column. Found rather than computed
/// from the expressions `view.mo` uses, so the tests fail when those
/// expressions are wrong.
def dialog_bounds (screen : Shared Screen) (rows : I64) (cols : I64) : DialogBounds :=
    let top : I64 := find_top screen 0 rows cols in
    let left : I64 := first_of screen top 0 cols "\u{256d}" in
    dialog_bounds_at top (find_bottom screen (rows - 1) cols) left
        (first_of screen top 0 cols "\u{256e}")
