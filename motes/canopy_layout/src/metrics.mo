/// The measurement seam: how wide text is, as a pair of FUNCTIONS.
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

/// How wide text is.
///
/// The solver never measures, so a width has to arrive as a size -- and the
/// measurement itself lives outside this mote, because parsing a font is not
/// pure data manipulation and `canopy` deliberately has no font parser. So a
/// `TextMetrics` is the seam: `size_of` answers "how big is this string at this
/// pixel size", `line_height_of` answers "how tall is one line". `canopy_text`
/// supplies a real one (`Font.text_metrics`), and `TextMetrics.monospace` is the
/// honest placeholder a test uses when a font file would only add noise.
///
/// A pair of closures rather than a class instance: the two questions are the
/// only ones a layout pass asks, and a class would force every caller to import
/// a dictionary. `trunk`'s `Program` is the precedent for carrying behaviour in a
/// value here.
///
/// ## The placeholder is EXACT for a monospaced face
///
/// `TextMetrics.monospace` assumes every character is one advance wide, which is
/// true for a monospaced face and false in general. That is why `canopy`'s phase
/// 2 gate wrote every expected rect as a literal: with this measurer the numbers
/// are arithmetic, so a wrong layout shows up as a wrong rect rather than as a
/// font quirk. Switching to a real font changes the literals and nothing else --
/// which is what the phase 3 gate re-runs prove.
pub struct TextMetrics {
    /// `s`'s size at `px`, on one line.
    size_of : String -> F64 -> Size,
    /// One line's height at `px`.
    line_height_of : F64 -> F64,
}

/// A fixed-advance measurer: `advance` pixels per character and `line_height`
/// pixels per line, both AT 16 px and scaled linearly from there.
pub def TextMetrics.monospace (advance : F64) (line_height : F64) : TextMetrics :=
    let size : String -> F64 -> Size :=
        fn (s : String) (px : F64) =>
            let scale : F64 := px / 16.0 in
            let z : Size :=
                { width := advance * I64.to_f64 (String.length s) * scale,
                    height := line_height * scale } in
            z in
    let lh : F64 -> F64 := fn (px : F64) => line_height * (px / 16.0) in
    { size_of := size, line_height_of := lh }

/// `s` at `px`, on one line.
pub def TextMetrics.size_of (m : TextMetrics) (s : String) (px : F64) : Size :=
    m.size_of s px

/// One line's height at `px`.
pub def TextMetrics.line_height (m : TextMetrics) (px : F64) : F64 :=
    m.line_height_of px
