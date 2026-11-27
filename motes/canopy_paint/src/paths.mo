/// Path commands: the segments a filled or stroked shape is made of.
///
/// A `PathCmd` list is a set of CONTOURS: each begins with `move_to`, continues
/// with segments, and ends at `close`. A shape with several contours (a glyph's
/// `o`, an `8`, a rounded rect's four corners) is ONE list rather than one list
/// per contour, because the fill rule is decided over the whole set: the
/// non-zero winding rule needs to see every contour to know which regions are
/// inside. Splitting the list would make an `o`'s counter fill solid.
///
/// Both curve forms are carried. TrueType outlines are quadratic and
/// PostScript/CFF outlines are cubic, so a renderer that accepted only one would
/// need a lossy conversion at some boundary; `canopy_text`'s glyph decoder
/// therefore emits `quad_to` and leaves it at that.
use canopy_layout {Point}

/// One path segment. `PathCmd` mirrors what both a rasterizer and a GPU
/// tessellator want, so neither renderer has to re-derive curves from a
/// higher-level shape.
pub type PathCmd {
    move_to (p : Point),
    line_to (p : Point),
    quad_to (c : Point) (p : Point),
    cubic_to (c1 : Point) (c2 : Point) (p : Point),
    /// Close the current contour, joining it back to its `move_to` point. A fill
    /// implies this at the end of a list, but a stroke does not: an open path is
    /// a real thing to draw, and only an explicit `close` caps the ends.
    close,
}

/// `cmd`'s end point, if it has one. `close` has none, which is why this is an
/// `Option` rather than a `Point` -- a caller tracking a current point must keep
/// the previous one when it sees a `close`.
pub def PathCmd.end_point (cmd : PathCmd) : Option Point :=
    match cmd {
        PathCmd.move_to p => Option.some p,
        PathCmd.line_to p => Option.some p,
        PathCmd.quad_to c p => Option.some p,
        PathCmd.cubic_to c1 c2 p => Option.some p,
        PathCmd.close => Option.none,
    }

/// Whether the command draws a segment (as opposed to starting or closing a
/// contour). An outline emitter uses this to avoid emitting a segment for the
/// first point of a contour.
pub def PathCmd.is_segment (cmd : PathCmd) : Bool :=
    match cmd {
        PathCmd.move_to p => false,
        PathCmd.close => false,
        _ => true,
    }

/// How many points the command carries, control points included.
pub def PathCmd.point_count (cmd : PathCmd) : I64 :=
    match cmd {
        PathCmd.move_to p => 1i64,
        PathCmd.line_to p => 1i64,
        PathCmd.quad_to c p => 2i64,
        PathCmd.cubic_to c1 c2 p => 3i64,
        PathCmd.close => 0i64,
    }
