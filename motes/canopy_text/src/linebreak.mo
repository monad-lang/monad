/// Line breaking: greedy wrapping at whitespace, measured in pixels.
///
/// The algorithm is a WORD-BASED greedy pass, which is the same one a browser's
/// default `white-space: normal` uses: split the text into words, then place them
/// one at a time, starting a new line when a word plus the space before it would
/// overflow. The word list is what makes each of the awkward cases fall out for
/// free instead of needing a special case:
///
///   * a word is never split, so an over-long word simply occupies an over-wide
///     line of its own (splitting needs a per-character break rule AND, for a real
///     font, a hyphenation dictionary -- an over-wide line is visible and obviously
///     wrong where a mid-word split is invisible and subtly wrong);
///   * whitespace is NORMALIZED: a run of spaces, tabs and newlines between two
///     words becomes one space, because that is what is drawn; a line's text is its
///     words joined by one space, so a line's measured width is exactly what a
///     reader sees and no trailing space is ever counted;
///   * no line begins or ends with whitespace, so a break cannot shift a line's
///     left edge.
///
/// What v1 does not do: hyphenation, balanced/optimal (Knuth-Plass) breaking,
/// `U+200B` zero-width opportunity, or CJK breaking between ideographs. A CJK run
/// with no spaces is one word, hence one very long line -- the honest failure, and
/// a character-class break table is Phase 9 work alongside the rest of Unicode
/// segmentation.
///
/// `breaks` is the companion a text area needs: split at HARD newlines only, with
/// no re-flow. Mixing the two (a greedy wrapper that also honours hard breaks)
/// makes a both-at-once rule no caller wants to reason about, so they are separate
/// functions over the same `Line` type.
use std::list {List.intercalate}
use canopy_layout {Size, TextMetrics}
use lib::font {Font, codepoint_at}
use lib::shape {Shaped, shape, shape_width}

/// One broken line: the text, its width in pixels, and where it began.
pub struct Line {
    text : String,
    width : F64,
    /// The byte offset of the line's FIRST character in the source. A line's text is
    /// a normalized join of its words, so this is not enough to slice the source
    /// back out -- it is what a caret needs, and `Line.text` is what a renderer
    /// draws.
    byte_offset : I64,
}

/// The line's text, with whitespace normalized to single spaces.
pub def Line.text (l : Line) : String := l.text

/// The line's measured width in pixels.
pub def Line.width (l : Line) : F64 := l.width

/// Where the line's first character is in the source.
pub def Line.byte_offset (l : Line) : I64 := l.byte_offset

/// A word: its text and its first byte in the source.
pub struct Word {
    text : String,
    offset : I64,
}

/// The words of `s`, in order, with whitespace runs collapsed away.
#[terminating]
pub def words (s : String) (at : I64) (stop : I64) : List Word :=
    word_walk s at stop List.empty

/// Walk `s`, skipping whitespace and collecting each non-whitespace run.
#[terminating]
def word_walk (s : String) (at : I64) (stop : I64) (acc : List Word) : List Word :=
    if I64.lt (I64.sub stop 1i64) at
    then List.reverse acc
    else
        let step : Pair I64 I64 := codepoint_at s at in
        match step {
            Pair.pair cp len =>
                if is_space cp
                then word_walk s (I64.add at len) stop acc
                else
                    let end_ : I64 := word_end s at stop in
                    let w : Word := { text := String.slice s at (I64.sub end_ at), offset := at } in
                    word_walk s (skip_spaces s end_ stop) stop (List.cons w acc),
        }

/// The end of the non-whitespace run starting at `at`.
#[terminating]
def word_end (s : String) (at : I64) (stop : I64) : I64 :=
    if I64.lt (I64.sub stop 1i64) at
    then at
    else
        let step : Pair I64 I64 := codepoint_at s at in
        match step {
            Pair.pair cp len =>
                if is_space cp then at else word_end s (I64.add at len) stop,
        }

/// Whether `cp` is whitespace: space, tab, newline and carriage return. Everything
/// else is part of a word, which is why an unbreakable script stays whole.
pub def is_space (cp : I64) : Bool :=
    Bool.or (I64.beq cp 32i64)
        (Bool.or (I64.beq cp 9i64) (Bool.or (I64.beq cp 10i64) (I64.beq cp 13i64)))

/// The byte offset of the first non-whitespace at or after `at`, up to `stop`.
#[terminating]
def skip_spaces (s : String) (at : I64) (stop : I64) : I64 :=
    if I64.lt (I64.sub stop 1i64) at
    then at
    else
        let step : Pair I64 I64 := codepoint_at s at in
        match step {
            Pair.pair cp len =>
                if is_space cp then skip_spaces s (I64.add at len) stop else at,
        }

// ═══ Greedy placement ═══

/// Break `s` into lines at most `width` pixels wide.
pub def wrap (f : Font) (s : String) (px : F64) (width : F64) : List Line :=
    let ws : List Word := words s 0i64 (String.length s) in
    if I64.beq (List.length ws) 0i64
    then List.cons empty_line List.empty
    else place f ws px width (space_advance f px) List.empty List.empty 0.0 0i64

/// Place each word: append it to the line in progress if it still fits (counting
/// the space before it), otherwise close that line and start a new one with it.
///
/// Four pieces of state travel together -- the finished lines (reversed), the words
/// on the line in progress (reversed), that line's width, and where it began --
/// because a record would need a field-update or a projection in every branch and
/// the recursive walk already carries them positionally.
///
/// A word wider than the whole line still starts a line, which is what keeps the
/// walk making progress: an over-long word ends up on its own over-wide line rather
/// than being split or dropped.
#[terminating]
def place (f : Font) (ws : List Word) (px : F64) (width : F64) (space : F64)
    (lines : List Line) (cur : List Word) (cur_width : F64) (cur_start : I64) : List Line :=
    match ws {
        List.empty => List.reverse (close_line cur lines cur_width cur_start),
        List.cons w rest =>
            place_word f rest w px width space lines cur cur_width cur_start,
    }

/// `place`'s decision for one word. Its own def so the width comparison and the
/// three outcomes read as one thing rather than as a nested `if` inside a `match`.
#[terminating]
def place_word (f : Font) (rest : List Word) (w : Word) (px : F64) (width : F64)
    (space : F64) (lines : List Line) (cur : List Word) (cur_width : F64) (cur_start : I64)
    : List Line :=
    let ww : F64 := measure_word f w px in
    if I64.beq (List.length cur) 0i64
    then place f rest px width space lines (List.cons w List.empty) ww w.offset
    else if F64.gt (cur_width + space + ww) width
    then
        let closed : List Line := close_line cur lines cur_width cur_start in
        place f rest px width space closed (List.cons w List.empty) ww w.offset
    else place f rest px width space lines (List.cons w cur) (cur_width + space + ww) cur_start

/// The line being built, onto the finished list. An empty line in progress adds
/// nothing, so the walk cannot emit a stray empty line.
def close_line (cur : List Word) (lines : List Line) (cur_width : F64) (cur_start : I64)
    : List Line :=
    if I64.beq (List.length cur) 0i64
    then lines
    else
        // `cur` was built by consing, so it is in reverse word order.
        let text : String := List.intercalate " " (word_texts (List.reverse cur)) in
        let l : Line := { text := text, width := cur_width, byte_offset := cur_start } in
        List.cons l lines

/// A finished empty line, for the empty-string case: a text widget with an empty
/// value still occupies one line box, and a layout pass relies on that.
def empty_line : Line :=
    let l : Line := { text := "", width := 0.0, byte_offset := 0i64 } in l

/// The words' texts, in order.
#[terminating]
def word_texts (ws : List Word) : List String :=
    match ws {
        List.empty => List.empty,
        List.cons w rest => List.cons w.text (word_texts rest),
    }

/// `w`'s width in pixels, through the shaping path so `wrap` and `shape` never
/// disagree.
def measure_word (f : Font) (w : Word) (px : F64) : F64 :=
    // Bound through `shape_width` rather than projected off a call: `(shape ...).width`
    // is an infix `.` on a call result, which the bootstrap host's lowering does not
    // support (see `shape_width`'s own note).
    shape_width f w.text px

/// One line's height at `px`, from the shaping path.
def shape_height (f : Font) (px : F64) : F64 :=
    let sh : Shaped := shape f "" px in
    sh.line_height

/// One space's advance at `px`: the separator between two words on a line.
def space_advance (f : Font) (px : F64) : F64 :=
    let gid : I64 := Font.glyph f 32i64 in
    I64.to_f64 (Font.advance_units f gid) * px / I64.to_f64 (Font.units_per_em f)

// ═══ Queries ═══

/// How many lines `s` occupies at `px` in `width`.
pub def wrap_count (f : Font) (s : String) (px : F64) (width : F64) : I64 :=
    List.length (wrap f s px width)

/// The height a wrapped `s` occupies at `px`.
pub def text_height (f : Font) (s : String) (px : F64) (width : F64) : F64 :=
    let n : I64 := wrap_count f s px width in
    let lh : F64 := shape_height f px in
    I64.to_f64 n * lh

/// The widest line's width: what a `shrink`-sized container wants to know.
#[terminating]
pub def longest_line (f : Font) (s : String) (px : F64) (width : F64) : F64 :=
    longest_of (wrap f s px width)

#[terminating]
def longest_of (ls : List Line) : F64 :=
    match ls {
        List.empty => 0.0,
        List.cons l rest =>
            let w : F64 := longest_of rest in
            if F64.gt l.width w then l.width else w,
    }

/// The widths of `ls`, in order.
#[terminating]
pub def wrap_widths (ls : List Line) : List F64 :=
    match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons l.width (wrap_widths rest),
    }

// ═══ Hard breaks ═══

/// `s` broken at hard newlines only: no re-flow, no whitespace normalization, so a
/// text area shows exactly what was typed.
pub def breaks (f : Font) (s : String) (px : F64) : List Line :=
    breaks_go f s px 0i64 0i64 List.empty

#[terminating]
def breaks_go (f : Font) (s : String) (px : F64) (start : I64) (at : I64)
    (acc : List Line) : List Line :=
    if I64.lt (I64.sub (String.length s) 1i64) at
    then List.reverse (List.cons (hard_line f s px start at) acc)
    else
        let b : I64 :=
            match String.get s at {
                Option.some v => U8.to_i64 v,
                Option.none => 0i64,
            } in
        if I64.beq b 10i64
        then
            breaks_go f s px (I64.add at 1i64) (I64.add at 1i64)
                (List.cons (hard_line f s px start at) acc)
        else breaks_go f s px start (I64.add at 1i64) acc

/// A hard-broken line, measured with the font, the newline itself excluded.
def hard_line (f : Font) (s : String) (px : F64) (start : I64) (end_ : I64) : Line :=
    let text : String := String.slice s start (I64.sub end_ start) in
    let w : F64 := shape_width f text px in
    { text := text, width := w, byte_offset := start }

// ═══ The layout seam ═══

/// `f` as a `canopy_layout` measurer: the bridge a layout pass, a renderer and a
/// text field all hold.
///
/// It lives here rather than in `font.mo` because it must answer wrapping
/// questions with `wrap`, and `wrap` needs a `Font`; declaring it in `font.mo`
/// would make the two modules import each other. The name stays `Font.text_metrics`
/// and `canopy_text/lib.mo` re-exports it, so a caller does not notice.
///
/// Every closure captures `f` and its byte source, so one value measures at any
/// pixel size and needs no re-parse per call.
pub def Font.text_metrics (f : Font) : TextMetrics :=
    let size : String -> F64 -> Size := fn (s : String) (px : F64) => Font.measure f s px in
    let lh : F64 -> F64 := fn (px : F64) => Font.line_height f px in
    let ascent : F64 -> F64 := fn (px : F64) => Font.ascent f px in
    let prefix : String -> F64 -> I64 -> F64 :=
        fn (s : String) (px : F64) (i : I64) => Font.prefix_width f s px i in
    let lines : String -> F64 -> F64 -> List String :=
        fn (s : String) (px : F64) (width : F64) => texts_of (wrap f s px width) in
    let wrapped : String -> F64 -> F64 -> Size :=
        fn (s : String) (px : F64) (width : F64) =>
            let z : Size :=
                { width := longest_line f s px width, height := text_height f s px width } in
            z in
    TextMetrics.of size lh ascent prefix lines wrapped 0i64

/// The text of each line, in order.
#[terminating]
def texts_of (ls : List Line) : List String :=
    match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons (Line.text l) (texts_of rest),
    }
