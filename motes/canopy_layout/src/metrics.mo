/// The measurement seam: how wide text is, as a set of FUNCTIONS.
///
/// This lives in `canopy_layout` rather than in `canopy` for the same reason the
/// solver does: `canopy` lowers an `Element` tree into a `LayoutSpec` and needs a
/// measurer to do it, `canopy_text` parses a font and SUPPLIES one, and neither may
/// depend on the other. A type both can name without importing an element model is
/// therefore layout vocabulary, and this is where layout vocabulary lives.
///
/// `canopy` re-exports it (`lib.mo`), so an app writes `TextMetrics` with `use
/// canopy` alone and never has to know which mote declares it.
use lib::types {Size}

/// What a layout, a renderer and a text field ask a face.
///
/// A record of closures rather than a class instance: these are the questions the
/// rest of Canopy actually asks, and a class would force every caller to import a
/// dictionary. `trunk`'s `Program` is the precedent for carrying behaviour in a
/// value here.
///
/// `font_id` is the id a `Primitive.text_run` should name so the renderer draws the
/// same face the measurer measured. It used to be hardcoded 0 in `render.mo`, which
/// silently made a second face unrepresentable.
pub struct TextMetrics {
    /// `s`'s size at `px`, on one line.
    size_of : String -> F64 -> Size,
    /// One line's height at `px`.
    line_height_of : F64 -> F64,
    /// Baseline-to-top distance at `px`.
    ascent_of : F64 -> F64,
    /// The advance of `s` up to BYTE offset `i`, at `px`. The offset is always on
    /// a UTF-8 boundary; `canopy::input` is what keeps that true.
    prefix_width : String -> F64 -> I64 -> F64,
    /// `s` broken into lines that fit `width` at `px`.
    wrap : String -> F64 -> F64 -> List String,
    /// The size of `s` wrapped at `width` and `px`: the width of the longest line
    /// and the height of all lines.
    wrapped_size : String -> F64 -> F64 -> Size,
    /// The renderer's name for the face these answers came from.
    font_id : I64,
}

/// Build a `TextMetrics` from its parts. Every field has a closure or a number,
/// so a caller that only wants to change one answer can still spell the rest.
pub def TextMetrics.of (size_of : String -> F64 -> Size)
    (line_height_of : F64 -> F64)
    (ascent_of : F64 -> F64)
    (prefix_width : String -> F64 -> I64 -> F64)
    (wrap : String -> F64 -> F64 -> List String)
    (wrapped_size : String -> F64 -> F64 -> Size)
    (font_id : I64) : TextMetrics :=
    { size_of := size_of,
        line_height_of := line_height_of,
        ascent_of := ascent_of,
        prefix_width := prefix_width,
        wrap := wrap,
        wrapped_size := wrapped_size,
        font_id := font_id }

/// A fixed-advance measurer: `advance` pixels per character and `line_height`
/// pixels per line, both AT 16 px and scaled linearly from there.
///
/// The placeholder is EXACT for a monospaced face. It has no line breaking (one
/// line is one line) and its ascent is the usual 0.8 em, which is enough for the
/// headless goldens that only care about geometry.
pub def TextMetrics.monospace (advance : F64) (line_height : F64) : TextMetrics :=
    let size : String -> F64 -> Size :=
        fn (s : String) (px : F64) =>
            let scale : F64 := px / 16.0 in
            let z : Size :=
                { width := advance * I64.to_f64 (String.length s) * scale,
                    height := line_height * scale } in
            z in
    let lh : F64 -> F64 := fn (px : F64) => line_height * (px / 16.0) in
    let ascent : F64 -> F64 := fn (px : F64) => px * 0.8 in
    let prefix : String -> F64 -> I64 -> F64 :=
        fn (s : String) (px : F64) (i : I64) => advance * I64.to_f64 i * (px / 16.0) in
    let one_line : String -> F64 -> F64 -> List String :=
        fn (s : String) (px : F64) (width : F64) => List.cons s List.empty in
    let wrapped : String -> F64 -> F64 -> Size :=
        fn (s : String) (px : F64) (width : F64) =>
            let scale : F64 := px / 16.0 in
            let z : Size :=
                { width := advance * I64.to_f64 (String.length s) * scale,
                    height := line_height * scale } in
            z in
    TextMetrics.of size lh ascent prefix one_line wrapped 0i64

/// `s` at `px`, on one line.
pub def TextMetrics.size_of (m : TextMetrics) (s : String) (px : F64) : Size :=
    m.size_of s px

/// One line's height at `px`.
pub def TextMetrics.line_height (m : TextMetrics) (px : F64) : F64 :=
    m.line_height_of px

/// The baseline offset at `px`.
pub def TextMetrics.ascent (m : TextMetrics) (px : F64) : F64 :=
    m.ascent_of px

/// The advance of `s` up to byte `i`, at `px`.
pub def TextMetrics.prefix (m : TextMetrics) (s : String) (px : F64) (i : I64) : F64 :=
    m.prefix_width s px i

/// `s` broken into lines that fit `width` at `px`.
pub def TextMetrics.wrap_lines (m : TextMetrics) (s : String) (px : F64) (width : F64)
    : List String :=
    m.wrap s px width

/// The size of `s` wrapped at `width` and `px`.
pub def TextMetrics.wrapped (m : TextMetrics) (s : String) (px : F64) (width : F64) : Size :=
    m.wrapped_size s px width

/// The `FontId` these answers came from.
pub def TextMetrics.font (m : TextMetrics) : I64 := m.font_id
