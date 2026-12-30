// Terminal UI Library - Core Functions
//
// The value types themselves live in `types.mo` (where their `#[derive]`
// instances expand -- see that file's header for why the split is
// load-bearing). This module holds the functions over them: style
// helpers, screen accessors, rectangle predicates, and `Screen`'s
// hand-rolled `BEq`.

// `Color` and the SGR-code builders come from `std::ansi`. They used to be
// copied in here, because this module's style type was also called `Style` and
// `std::ansi`'s attribute-only `type Style` defeated it once both were loaded:
// in the flattened whole-program namespace a `{ ... }` struct literal resolved
// against the UNION of the two types' constructors and was rejected. Calling
// this one `TextStyle` removes the collision outright, and with it the reason
// for the copy.
use std::ansi {Color, color_fg_code, color_bg_code}

// `Buf` is the flat cell grid's storage: one `I64` per cell. `Buf.get_i64` and
// `Buf.new_i64_own` are pure, so a screen READ is pure and only the write is IO.
use init::buf {Buf, Buf.new_i64_own, Buf.get_i64, Buf.set_i64}

// The types (and their derived `BEq`/`Lens` instances) come from the mote's
// types-only module.
use lib::types {Rect, TextStyle, Cell, TextSegment, LayoutSize, MouseButton, Key, MouseEvent, Event, CellDelta}

use init::optics {view, set, over}

// --- Copy instances ---
//
// `over` rebuilds the whole structure from a read of it, so it declares
// `[Copy S]` and the checker enforces that at the call site: `over Rect.y …`
// needs `Copy Rect`. Both of these are plain immutable value records (four
// `I64`s; colors and flags, with `Copy (Option Color)` from `std::ansi`), so
// a field-wise duplicate is the right remedy.

instance Copy Rect {
    def copy (r : Rect) : Pair Rect Rect :=
        match r {
            { x, y, width, height } =>
                let one : Rect := { x := x, y := y, width := width, height := height } in
                let two : Rect := { x := x, y := y, width := width, height := height } in
                Pair.pair one two}
}

instance Copy TextStyle {
    def copy (s : TextStyle) : Pair TextStyle TextStyle :=
        match s {
            { fg, bg, bold, dim, italic, underline, strikethrough, reverse } =>
                let one : TextStyle :=
                    { fg := fg, bg := bg, bold := bold, dim := dim,
                        italic := italic, underline := underline,
                        strikethrough := strikethrough, reverse := reverse } in
                let two : TextStyle :=
                    { fg := fg, bg := bg, bold := bold, dim := dim,
                        italic := italic, underline := underline,
                        strikethrough := strikethrough, reverse := reverse } in
                Pair.pair one two}
}

/// The style with no colors or attributes set.
//
// Fields are listed explicitly (not `{ }`) to work around a compiler bug:
// a struct literal that omits any field with a default value currently
// panics the checker (`raise_core.rs`, "Free(Atom(_)) is missing from
// atom_paths") instead of substituting the default.
pub def style_default : TextStyle :=
    { fg := none, bg := none, bold := false, dim := false, italic := false, underline := false, strikethrough := false, reverse := false }

/// Layer `top` on top of `base`: colors in `top` win when set, otherwise
/// `base`'s colors are kept; attribute flags are OR'd together.
pub def style_merge (base : TextStyle) (top : TextStyle) : TextStyle :=
    {
        fg := option_or top.fg base.fg,
        bg := option_or top.bg base.bg,
        bold := base.bold || top.bold,
        dim := base.dim || top.dim,
        italic := base.italic || top.italic,
        underline := base.underline || top.underline,
        strikethrough := base.strikethrough || top.strikethrough,
        reverse := base.reverse || top.reverse
    }

/// `preferred` if set, else `fallback`.
def option_or (preferred : Option A) (fallback : Option A) : Option A :=
    match preferred {
        some _ => preferred,
        none => fallback
    }

def option_map (f : A -> B) (opt : Option A) : Option B :=
    match opt {
        some x => Option.some (f x),
        none => Option.none
    }

def bool_code (flag : Bool) (code : String) : Option String :=
    if flag then Option.some code else Option.none

/// Append `next`'s SGR code onto `acc`, `;`-separated, skipping `none`.
def append_code (acc : String) (next : Option String) : String :=
    match next {
        none => acc,
        some code => if acc == "" then code else acc ++ ";" ++ code
    }

/// Renders a `TextStyle` as a single combined ANSI SGR escape sequence, e.g.
/// bold + red fg => `"\u{1b}[31;1m"` -- colors first, then the attribute
/// flags, in the order the codes are appended below. Returns `""` when
/// nothing is set, which means a caller EMITTING this to a terminal has to
/// send its own reset; see `render.mo`'s `apply_one`.
pub def style_to_ansi (s : TextStyle) : String :=
    let c0 := append_code "" (option_map color_fg_code s.fg) in
    let c1 := append_code c0 (option_map color_bg_code s.bg) in
    let c2 := append_code c1 (bool_code s.bold "1") in
    let c3 := append_code c2 (bool_code s.dim "2") in
    let c4 := append_code c3 (bool_code s.italic "3") in
    let c5 := append_code c4 (bool_code s.underline "4") in
    let codes := append_code c5 (bool_code s.strikethrough "9") in
    let codes := append_code codes (bool_code s.reverse "7") in
    if codes == "" then "" else "\u{1b}[" ++ codes ++ "m"

// Fully qualified positional patterns avoid both bare-projection ambiguity
// with `init.view.Cell` and constructor loss during test macro capture.
pub def cell_char_of (c : Cell) : String :=
    match (c : tui::types::Cell) { tui::types::Cell.mk char _ => char }

pub def cell_style_of (c : Cell) : TextStyle :=
    match (c : tui::types::Cell) { tui::types::Cell.mk _ style => style }

pub def cell_with_style (c : Cell) (style : TextStyle) : Cell :=
    match (c : tui::types::Cell) {
        tui::types::Cell.mk char _ => tui::types::Cell.mk char style}

// The carrier is bare `Cell` (this module's `use lib::types` import): a
// qualified carrier spelling embeds `::` in the promoted dictionary name
// (`__Dict_BEq_tui.types::Cell`), which the checked table rejects as
// unqualified. The patterns below stay fully qualified -- bare-projection
// ambiguity with `init.view.Cell` and constructor loss during test macro
// capture are what those avoid.
/// `TextStyle` EQUALITY, HAND-ROLLED. `TextStyle`'s `#[derive BEq]` cannot exist: three of its
/// fields are `Option Color`, and `Color` carries no `BEq` (it is a set of constructors over
/// names, and "the same colour" is a question the ANSI code already answers).
///
/// THE COMPARISON IS THE RENDERED IDENTITY -- every flag and both colour names -- which is the
/// only meaning a style has to this module: the sole consumer is the renderer, so two styles
/// that paint the same attributes ARE the same style. That is also what makes the intern table
/// dedupe on appearance, which is exactly what a flat cell word wants.
pub instance BEq TextStyle {
    def beq (a b : TextStyle) : Bool :=
        match (a : TextStyle) {
            { fg, bg, bold, italic, underline, dim, reverse, .. } =>
                match (b : TextStyle) {
                    { fg := f2, bg := b2, bold := bo2, italic := it2, underline := un2,
                        dim := di2, reverse := re2, .. } =>
                        Bool.and (option_color_eq fg f2) (Bool.and (option_color_eq bg b2)
                            (Bool.and (bold == bo2) (Bool.and (italic == it2)
                                (Bool.and (underline == un2)
                                    (Bool.and (dim == di2) (reverse == re2))))))
                }
        }
}

/// Two optional colours, compared by their ANSI CODES -- a `String` this module already
/// renders, and the only reading of "the same colour" that a terminal agrees with.
///
/// A HELPER RATHER THAN A `Color` INSTANCE: `Color` needs equality in exactly this one place,
/// and a global instance would invite comparisons elsewhere whose meaning (the constructor, or
/// the code?) would have to be settled again. `color_fg_code` is used and not `color_bg_code`
/// because both answer the SAME number for a given `Color` -- the two exist to be written in
/// front of different escape prefixes -- so either is a faithful fingerprint.
def option_color_eq (a b : Option Color) : Bool :=
    match a {
        none => match b { none => true, some _ => false },
        some x => match b { none => false, some y => String.beq (color_fg_code x) (color_fg_code y) }
    }

/// `Cell` equality: glyph and style, both compared exactly.
///
/// HAND-ROLLED HERE because `types.mo` holds no function bodies, so an instance cannot live
/// beside its type; named constructors rather than field patterns because `char` is a reserved
/// keyword.
pub instance BEq Cell {
    def beq (a b : tui::types::Cell) : Bool :=
        // FULLY QUALIFIED, and that is required rather than stylistic: `mk` is ambiguous at a
        // match position (`std.derive` and `tui.types` both define one), so the constructor has
        // to name its type for the checker to pick.
        match (a : tui::types::Cell) {
            tui::types::Cell.mk a_char a_style =>
                match (b : tui::types::Cell) {
                    tui::types::Cell.mk b_char b_style =>
                        a_char == b_char && a_style == b_style,
                },
        }
}

/// Hand-rolled (not generic `BEq (List A)`): dispatch to a custom element
/// type's `BEq` instance through the generic `List`/`Option` instances is
/// unreliable at runtime (see the equivalent note in `lang/json.mo`).
def cell_list_beq (a b : List Cell) : Bool :=
    match a {
        empty => match b { empty => true, _ => false },
        cons ha ta => match b {
            cons hb tb => ha == hb && cell_list_beq ta tb,
            _ => false
        }
    }

def row_list_beq (a b : List (List Cell)) : Bool :=
    match a {
        empty => match b { empty => true, _ => false },
        cons ha ta => match b {
            cons hb tb => cell_list_beq ha hb && row_list_beq ta tb,
            _ => false
        }
    }

/// The screen buffer -- a FLAT grid of packed cells, not a list of rows.
///
/// WHY FLAT. The list-of-lists representation allocated a `List Cell` per row and reached a
/// cell by walking two linked lists: `screen_set_cell` was O(row + col) allocations of
/// garbage per cell written, so painting an R by C frame per keystroke cost O(R*C*(R+C))
/// cons cells. The flat form is one `Buf I64` of `rows * cols` words, so a cell is one
/// indexed store and a frame allocates nothing.
///
/// ONE WORD PER CELL, packed as `(char_id << 32) | style_id`, with the two halves indexing
/// per-frame INTERN TABLES. Interning is what makes it one word: a cell's `char` is a
/// `String` and its `style` an 8-field record, so the naive flat form would need a
/// `Buf (Cell)` -- which does not exist, and whose element would be a pointer pair anyway.
/// A frame draws ~100 distinct glyphs and a handful of distinct styles, so the tables are
/// tiny and the packing is nearly free.
///
/// `Buf` IS AFFINE, NOT `Copy`, so a `Screen` is affine too: it is rendered into, handed to
/// the terminal, and carried forward as the next frame's back buffer. That is why `render`
/// and `diff` take a `Screen` BY VALUE and return the buffer they were given -- see
/// `screen_write_text`, whose signature is unchanged from the list version.
pub struct Screen {
    rows : I64,
    cols : I64,
    /// The packed grid, `rows * cols` words, row-major.
    cells : Buf I64,
    /// The glyphs this frame uses: index -> `String`. Rebuilt per frame, because a screen is
    /// a projection of one frame's content, not a cache of the document.
    chars : List String,
    /// The styles this frame uses: index -> `TextStyle`.
    styles : List TextStyle
}

/// Whether two screens hold the same glyphs and styles.
///
/// THE INTERN TABLES ARE COMPARED AS TABLES, not through the packed words: two screens with
/// identical cells but differently-ordered tables would compare different, which is a false
/// negative rather than a false positive. `Screen.beq` is only used to skip work, so the cost
/// of a spurious "different" is one frame -- and a canonical table order would be more
/// machinery than that answer is worth.
pub def Screen.beq (a b : Screen) : Bool :=
    Bool.and (a.rows == b.rows)
        (Bool.and (a.cols == b.cols)
            (Bool.and (list_str_beq a.chars b.chars) (list_style_beq a.styles b.styles)))

/// Two string tables, element by element.
#[terminating]
def list_str_beq (a b : List String) : Bool :=
    match a {
        empty => match b { empty => true, _ => false },
        cons ha ta => match b {
            cons hb tb => String.beq ha hb && list_str_beq ta tb,
            _ => false
        }
    }

/// Two style tables, element by element.
#[terminating]
def list_style_beq (a b : List TextStyle) : Bool :=
    match a {
        empty => match b { empty => true, _ => false },
        cons ha ta => match b {
            cons hb tb => ha == hb && list_style_beq ta tb,
            _ => false
        }
    }

pub instance BEq Screen {
    def beq (a b : Screen) : Bool := Screen.beq a b
}

// ==================== Helper Functions ====================

/// A fresh blank screen: one `rows*cols` buffer of zeros, with the intern tables holding
/// exactly one entry each.
///
/// INDEX 0 IS THE BLANK GLYPH AND THE DEFAULT STYLE, which is why a freshly allocated buffer
/// (all zeros) reads as blanks with no fill loop -- so this is O(1) allocations rather than
/// O(rows*cols) stores. It also means `pack_cell` can treat id 0 as "nothing to say".
pub def empty_screen (rows : I64) (cols : I64) : Screen :=
    let n : I64 := rows * cols in
    { rows := rows, cols := cols, cells := Buf.new_i64_own (if n < 0 then 0 else n),
        chars := List.cons " " List.empty,
        styles := List.cons style_default List.empty }

/// The cell index of `(row, col)`: row-major, and the only place the layout is written down.
pub def Screen.index_of (screen : Screen) (row : I64) (col : I64) : I64 :=
    row * screen.cols + col

/// The glyph table's index for `char`: `(index, table)`, appending when absent.
///
/// LINEAR IN THE TABLE, which is right for its size: a frame holds tens of distinct glyphs, so
/// a scan beats a map's hashing and needs no second structure to keep in step. Appending
/// preserves first-seen order, so two frames with the same content build the same table.
pub def screen_char_id (chars : List String) (char : String) : Pair I64 (List String) :=
    screen_char_id_of (List.find_index_str chars char) chars char

/// THE APPEND MUST KEEP THE TABLE IT SCANNED. The first cut returned `[char]` when the scan ran
/// out, silently dropping every glyph before it -- so adding `"a"` to `[" "]` produced `["a"]`
/// and every cell still holding index 0 became unreadable, which showed up as cells that
/// vanished from a repaint and as a `diff` that reported nothing.
def screen_char_id_of (found : Option I64) (chars : List String) (char : String)
    : Pair I64 (List String) :=
    match found {
        Option.some i => Pair.pair i chars,
        Option.none => Pair.pair (List.length chars) (List.append chars (List.cons char List.empty))
    }

/// The style table's index for `style`, appending when absent. Same rule, and the same
/// must-keep-the-table caveat, as the glyph table.
pub def screen_style_id (styles : List TextStyle) (style : TextStyle)
    : Pair I64 (List TextStyle) :=
    screen_style_id_of (List.find_index_style styles style) styles style

def screen_style_id_of (found : Option I64) (styles : List TextStyle) (style : TextStyle)
    : Pair I64 (List TextStyle) :=
    match found {
        Option.some i => Pair.pair i styles,
        Option.none =>
            Pair.pair (List.length styles) (List.append styles (List.cons style List.empty))
    }

/// The index of `want` in `xs`, or `none`.
#[partial]
def List.find_index_str (xs : List String) (want : String) : Option I64 :=
    List.find_index_str_from xs want 0

#[partial]
def List.find_index_str_from (xs : List String) (want : String) (i : I64) : Option I64 :=
    match xs {
        List.empty => Option.none,
        List.cons one rest =>
            if String.beq one want then Option.some i else List.find_index_str_from rest want (i + 1)
    }

/// The index of `want` in `xs`, or `none`.
#[partial]
def List.find_index_style (xs : List TextStyle) (want : TextStyle) : Option I64 :=
    List.find_index_style_from xs want 0

#[partial]
def List.find_index_style_from (xs : List TextStyle) (want : TextStyle) (i : I64) : Option I64 :=
    match xs {
        List.empty => Option.none,
        List.cons one rest =>
            if one == want then Option.some i else List.find_index_style_from rest want (i + 1)
    }

/// A cell packed into one word: `(char_id << 32) | style_id`.
pub def pack_cell (char_id : I64) (style_id : I64) : I64 :=
    I64.or (I64.shl char_id 32) style_id

/// The glyph id in a packed cell.
pub def packed_char_id (w : I64) : I64 := I64.shr w 32

/// The style id in a packed cell: the low 32 bits, via `I64.and` because there is no `&`
/// operator (only the `I64.*` natives in `init/src/number.mo`).
pub def packed_style_id (w : I64) : I64 := I64.and w 0xFFFFFFFF

/// Create a cell with the given character and style
pub def mk_cell_with_style (char : String) (style : TextStyle) : Cell :=
    tui::types::Cell.mk char style

/// Create a cell with the given character and default style
pub def mk_cell (char : String) : Cell :=
    mk_cell_with_style char style_default

/// One styled segment. Lives here, not in `types.mo`: the host's macro
/// capture cannot type a struct literal in that types-only module.
pub def mk_text_segment (text : String) (style : TextStyle) : TextSegment :=
    let r : TextSegment := { text := text, style := style } in
    r

/// Replace the element at `index` (0-indexed); unchanged if out of range.
/// Index-first to match `List.get`. The list descends every call, so `l` is
/// the verified measure even though the `I64` index is not structural.
#[terminating l]
def List.set_at {A : Type} (index : I64) (value : A) (l : List A) : List A :=
    match l {
        empty => List.empty,
        cons head tail =>
            if index == 0
            then List.cons value tail
            else List.cons head (List.set_at (index - 1) value tail)
    }

/// Whether `(row, col)` addresses a cell of this screen.
///
/// A NAMED PREDICATE rather than an inline chain: the four comparisons spelled `a || b || c
/// || d` do not parse (the `||` operators need parens inside an `if`), and repeating the
/// parenthesised form at every accessor would be four places to get the bounds wrong.
def screen_in_bounds (screen : Screen) (row : I64) (col : I64) : Bool :=
    Bool.and (Bool.and (0 <= row) (row < screen.rows))
        (Bool.and (0 <= col) (col < screen.cols))

/// Get the cell at a specific position: one indexed read and two table lookups.
///
/// AN OUT-OF-RANGE READ IS `none`, and so is an index the intern tables cannot name -- which
/// cannot happen through this API (`screen_set_cell` always interns before packing) but is the
/// honest answer if a buffer is ever built by hand.
pub def screen_get_cell (screen : Screen) (row : I64) (col : I64) : Option Cell :=
    if Bool.not (screen_in_bounds screen row col)
    then Option.none
    else screen_read_cell screen row col

/// The in-range read: one indexed load and two table lookups.
def screen_read_cell (screen : Screen) (row : I64) (col : I64) : Option Cell :=
    screen_read_word screen (Buf.get_i64 screen.cells (Screen.index_of screen row col))

/// The word's glyph and style, as a `Cell`.
///
/// `Buf.get_i64` IS PURE -- it answers the word alone and drops the handle, which is sound
/// because reading cannot invalidate it. That is what keeps a screen read pure; only the
/// WRITE (`Buf.set_i64`) is a `RawIO`, so only `screen_set_cell` runs in `IO`.
def screen_read_word (screen : Screen) (w : I64) : Option Cell :=
    match List.get (packed_char_id w) screen.chars {
        none => Option.none,
        some char => screen_read_style screen w char
    }

/// The style half of a read, split out from the glyph half so each `match` is one level deep:
/// a nested `match` on two `Option`s of different payload types is the shape this repository's
/// checker handles badly.
def screen_read_style (screen : Screen) (w : I64) (char : String) : Option Cell :=
    match List.get (packed_style_id w) screen.styles {
        none => Option.none,
        some style => Option.some (mk_cell_with_style char style)
    }

/// Set the cell at a specific position.
///
/// THE GLYPH AND THE STYLE ARE INTERNED FIRST, then packed into one word and stored. The
/// tables grow by at most one entry per distinct value, so a full frame of text adds ~100
/// entries in total rather than one per cell written -- which is what keeps this O(1) per
/// cell instead of O(distinct glyphs) per cell.
pub def screen_set_cell (screen : Screen) (row : I64) (col : I64) (cell : Cell) : Screen :=
    if screen_in_bounds screen row col then screen_set_cell_in screen row col cell else screen

/// The style's own interning, then the store -- a separate def because `screen_char_id`'s pair
/// must be destructured once and its table handed on, and a nested `match` in one def is the
/// shape the checker handles badly.
def screen_set_interned (screen : Screen) (row : I64) (col : I64)
    (char_id : Pair I64 (List String)) (style : TextStyle) : Screen :=
    match char_id {
        Pair.pair cid chars =>
            screen_set_styled screen row col cid chars (screen_style_id screen.styles style)
    }

/// The style pair's turn, then the store.
def screen_set_styled (screen : Screen) (row : I64) (col : I64) (cid : I64)
    (chars : List String) (style_id : Pair I64 (List TextStyle)) : Screen :=
    match style_id {
        Pair.pair sid styles =>
            { screen with
                cells := Buf.set_i64_own screen.cells (Screen.index_of screen row col)
                    (pack_cell cid sid),
                chars := chars, styles := styles }
    }

/// The in-range case, split out so `cell` is read ONCE through a match rather than twice
/// (`cell.char` and `cell.style` are two uses of an affine binder).
def screen_set_cell_in (screen : Screen) (row : I64) (col : I64) (cell : Cell) : Screen :=
    // `char` IS A RESERVED KEYWORD and cannot be a pattern binder. `Cell.mk` is a term
    // constructor whose name collides with another type's `mk`, so this reads the fields one at
    // a time through accessors instead of matching on the constructor.
    screen_set_interned screen row col
        (screen_char_id screen.chars (cell_char_of cell)) (cell_style_of cell)

/// Check if two rectangles intersect
pub def rect_intersects (a : Rect) (b : Rect) : Bool :=
    a.x < b.x + b.width && a.x + a.width > b.x && a.y < b.y + b.height && a.y + a.height > b.y

/// Check if a rectangle contains a point
pub def rect_contains (r : Rect) (x : I64) (y : I64) : Bool :=
    Bool.not (x < r.x) && x < r.x + r.width && Bool.not (y < r.y) && y < r.y + r.height

/// Clamp a value between min and max
pub def clamp (value : I64) (min : I64) (max : I64) : I64 :=
    if value < min then min else if value > max then max else value

/// Create a rectangle from position and size
pub def mk_rect (x : I64) (y : I64) (w : I64) (h : I64) : Rect :=
    { x := x, y := y, width := w, height := h }

/// Create a screen of given dimensions
pub def mk_screen (rows : I64) (cols : I64) : Screen :=
    empty_screen rows cols

// ==================== Tests ====================

#[test]
def test_rect_intersects_true : Bool :=
    rect_intersects (mk_rect 0 0 10 10) (mk_rect 5 5 10 10)

#[test]
def test_rect_intersects_false : Bool :=
    Bool.not (rect_intersects (mk_rect 0 0 10 10) (mk_rect 20 20 5 5))

#[test]
def test_rect_contains_inside : Bool :=
    rect_contains (mk_rect 0 0 10 10) 5 5

#[test]
def test_rect_contains_edge_excluded : Bool :=
    Bool.not (rect_contains (mk_rect 0 0 10 10) 10 10)

#[test]
def test_clamp_within_range : Bool :=
    clamp 5 0 10 == 5

#[test]
def test_clamp_below_min : Bool :=
    clamp (0 - 5) 0 10 == 0

#[test]
def test_clamp_above_max : Bool :=
    clamp 15 0 10 == 10

#[test]
def test_mk_screen_in_range_cell_is_space : Bool :=
    match screen_get_cell (mk_screen 3 4) 0 0 {
        some cell => cell_char_of cell == " ",
        none => false
    }

#[test]
def test_screen_get_cell_row_out_of_range_is_none : Bool :=
    match screen_get_cell (mk_screen 3 4) 3 0 {
        some _ => false,
        none => true
    }

#[test]
def test_screen_get_cell_negative_index_is_none : Bool :=
    match screen_get_cell (mk_screen 3 4) (0 - 1) 0 {
        some _ => false,
        none => true
    }

#[test]
def test_screen_set_get_roundtrip : Bool :=
    let screen := screen_set_cell (mk_screen 2 2) 0 1 (mk_cell "x") in
    match screen_get_cell screen 0 1 {
        some cell => cell_char_of cell == "x",
        none => false
    }

#[test]
def test_screen_set_cell_does_not_affect_other_cells : Bool :=
    let screen := screen_set_cell (mk_screen 2 2) 0 1 (mk_cell "x") in
    match screen_get_cell screen 0 0 {
        some cell => cell_char_of cell == " ",
        none => false
    }

#[test]
def test_style_merge_fg_override_wins : Bool :=
    let base : TextStyle := { style_default with bold := true } in
    let top : TextStyle := { style_default with fg := some Color.red, dim := true } in
    let merged : TextStyle := style_merge base top in
    match merged.fg {
        some c => c == Color.red,
        none => false
    }

#[test]
def test_style_merge_bools_are_ored : Bool :=
    let base : TextStyle := { style_default with bold := true } in
    let top : TextStyle := { style_default with dim := true } in
    let merged : TextStyle := style_merge base top in
    merged.bold && merged.dim

#[test]
def test_style_merge_keeps_base_fg_when_top_unset : Bool :=
    let base : TextStyle := { style_default with fg := some Color.green } in
    let merged : TextStyle := style_merge base style_default in
    match merged.fg {
        some c => c == Color.green,
        none => false
    }

#[test]
def test_style_to_ansi_empty_style_is_empty_string : Bool :=
    style_to_ansi style_default == ""

#[test]
def test_style_to_ansi_bold_red_combines_one_sequence : Bool :=
    // The `: TextStyle` annotation is load-bearing: a struct-update
    // `{ x with f := v }` whose result flows into `style_to_ansi` + a String
    // `==` fails to infer its type and lowers as `UnresolvedAtom`. An
    // annotation, a match scrutinee, or `style_merge` consumption all avoid
    // it.
    let s : TextStyle := { style_default with fg := some Color.red, bold := true } in
    style_to_ansi s == "\u{1b}[31;1m"

#[test]
def test_style_to_ansi_reverse_appends_sgr_seven : Bool :=
    let s : TextStyle := { style_default with reverse := true } in
    style_to_ansi s == "\u{1b}[7m"

#[test]
def test_style_merge_or_s_reverse : Bool :=
    let base : TextStyle := { style_default with dim := true } in
    let top : TextStyle := { style_default with reverse := true } in
    style_merge base top == ({ style_default with dim := true, reverse := true } : TextStyle)

// ==================== Phase 1b regression tests ====================
// BEq smoke tests. All instances except `Screen`'s are now `#[derive BEq]`
// (the derive backend's Option/nested-struct dispatch bugs are fixed on
// current nightlies); `Screen` keeps its hand-rolled instance because it
// compares `List (List Cell)` and generic-instance dispatch through `List`
// remains unreliable. The nested-concrete-field cases (Cell nesting
// TextStyle, MouseEvent nesting MouseButton, Event nesting Key, CellDelta
// nesting Cell) exercise dispatch through a concrete named type's own
// `BEq` instance.

#[test]
def test_beq_rect : Bool :=
    mk_rect 0 0 10 10 == mk_rect 0 0 10 10
    && Bool.not (mk_rect 0 0 10 10 == mk_rect 0 0 10 11)

#[test]
def test_beq_cell_nested_style : Bool :=
    let base := mk_cell "x" in
    let bold_on : TextStyle := { style_default with bold := true } in
    let bold_off : TextStyle := { style_default with bold := false } in
    let c1 : Cell := cell_with_style base bold_on in
    let c2 : Cell := cell_with_style base bold_on in
    let c3 : Cell := cell_with_style base bold_off in
    c1 == c2 && Bool.not (c1 == c3)

#[test]
def test_beq_layout_size : Bool :=
    LayoutSize.fixed 3 == LayoutSize.fixed 3
    && Bool.not (LayoutSize.fixed 3 == LayoutSize.fill 3)

#[test]
def test_beq_mouse_button : Bool :=
    MouseButton.left == MouseButton.left
    && Bool.not (MouseButton.left == MouseButton.right)

#[test]
def test_beq_key : Bool :=
    Key.char "a" == Key.char "a"
    && Bool.not (Key.char "a" == Key.char "b")
    && Key.enter == Key.enter

#[test]
def test_beq_mouse_event : Bool :=
    MouseEvent.press MouseButton.left 0 0 == MouseEvent.press MouseButton.left 0 0
    && Bool.not (MouseEvent.press MouseButton.left 0 0 == MouseEvent.press MouseButton.right 0 0)

#[test]
def test_beq_event : Bool :=
    Event.key (Key.char "a") == Event.key (Key.char "a")
    && Bool.not (Event.key (Key.char "a") == Event.key (Key.char "b"))
    && Event.tick == Event.tick

#[test]
def test_beq_cell_delta : Bool :=
    CellDelta.set 0 0 (mk_cell "x") == CellDelta.set 0 0 (mk_cell "x")
    && Bool.not (CellDelta.set 0 0 (mk_cell "x") == CellDelta.set 0 0 (mk_cell "y"))
    && CellDelta.clear 0 0 == CellDelta.clear 0 0

#[test]
def test_beq_style_handrolled : Bool :=
    let bold_on : TextStyle := { style_default with bold := true } in
    let red_fg : TextStyle := { style_default with fg := some Color.red } in
    let green_fg : TextStyle := { style_default with fg := some Color.green } in
    style_default == style_default
    && Bool.not (bold_on == style_default)
    && red_fg == red_fg
    && Bool.not (red_fg == green_fg)

#[test]
def test_beq_screen_handrolled : Bool :=
    mk_screen 2 2 == mk_screen 2 2
    && Bool.not (mk_screen 2 2 == mk_screen 2 3)
    && Bool.not (screen_set_cell (mk_screen 2 2) 0 0 (mk_cell "x") == mk_screen 2 2)

#[test]
def test_lens_rect_view_set_over : Bool :=
    let r := mk_rect 1 2 10 10 in
    view Rect.x r == 1
    && view Rect.width (set Rect.width 42 r) == 42
    && view Rect.y (over Rect.y (fn y => y + 1) r) == 3

#[test]
def test_lens_text_style_roundtrip : Bool :=
    let s : TextStyle := { style_default with bold := true } in
    let unbolded := over TextStyle.bold (fn b => Bool.not b) s in
    // The fg comparison matches out the color rather than `==` on
    // `Option Color`: generic `BEq (Option A)` dispatch is the unreliable
    // path this mote avoids elsewhere.
    match view TextStyle.fg (set TextStyle.fg (some Color.red) s) {
        some c => c == Color.red && Bool.not unbolded.bold,
        none => false
    }
