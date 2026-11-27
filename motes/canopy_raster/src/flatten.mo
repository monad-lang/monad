/// `PathCmd` into straight segments: the step before coverage.
///
/// A coverage rasterizer accumulates SIGNED AREA per pixel column from straight
/// edges, so a curve has to become lines first. Flattening here keeps every later
/// stage linear: `coverage.mo` never learns what a quadratic is, and a GPU
/// tessellator in Phase 8 can flatten the same commands with its own tolerance
/// without touching the fill rule.
///
/// ## The tolerance, and why it is a CONSTANT
///
/// The plan says "0.25 px tolerance", and that is a deviation error, not a fixed
/// subdivision count: a curve is split until the chord deviates from it by no more
/// than `TOLERANCE`. A count-based subdivision would under-sample a long curve and
/// over-sample a short one, and the artifact is exactly the visible corner a
/// reader notices on a large glyph.
///
/// The curve's deviation from its chord is bounded by a quarter of the second
/// difference at the midpoint, so the number of pieces is
/// `ceil(sqrt(deviation / TOLERANCE))` -- for a quadratic, the deviation is
/// `|p0 - 2c + p1| / 4`. The constant is deliberately not a parameter: a caller
/// that could pick 4 px would get a visibly faceted glyph, and the plan fixed the
/// number for a reason.
use canopy_layout {Point}
use canopy_paint {PathCmd}

/// The maximum deviation, in pixels, between a curve and the lines that replace it.
pub def tolerance : F64 := 0.25

/// The largest number of pieces one curve may be split into. A cap matters
/// because a degenerate control point (a very long curve with a tiny deviation
/// denominator) would otherwise request thousands of segments and hang a frame;
/// 64 pieces of a glyph curve is already far past what any display needs.
pub def max_pieces : I64 := 64i64

/// One straight edge in device pixels.
pub struct Segment {
    x0 : F64,
    y0 : F64,
    x1 : F64,
    y1 : F64,
}

/// A flattened contour list: one list of segments per `PathCmd` subpath, so a
/// fill can still tell an `o`'s counter from its outer ring if it ever needs to.
///
/// v1 does NOT use that separation -- the non-zero winding rule over the whole
/// segment set is exactly what makes a counter a hole -- but keeping the grouping
/// means a later even-odd mode or a stroke offset is a change here rather than a
/// re-flatten.
pub struct Contour {
    segments : List Segment,
}

/// A `Contour` holding `segments`.
pub def contour (segments : List Segment) : Contour :=
    let c : Contour := { segments := segments } in c

/// A `Segment` from four coordinates.
pub def segment (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) : Segment :=
    let s : Segment := { x0 := x0, y0 := y0, x1 := x1, y1 := y1 } in s

/// Nothing, as a `Contour` list, so a caller can name an empty flatten result.
pub def arc_none : List Contour := List.empty

/// Whether the segment is horizontal. A horizontal edge contributes no area, so
/// `coverage.mo` skips it -- and a scanline that only walked non-horizontal edges
/// would miss the spans it starts.
pub def Segment.is_horizontal (s : Segment) : Bool := F64.beq s.y0 s.y1

// ═══ Flattening ═══

/// `cmds` as contours of straight segments.
///
/// The walk keeps the current subpath's segments and the last point. `move_to`
/// closes the previous subpath and starts a new one; `close` draws the edge back
/// to the subpath's start and finishes it. A trailing subpath with no `close` is
/// still emitted -- a fill implies closure, and dropping it would lose the shape.
pub def flatten (cmds : List PathCmd) : List Contour :=
    let segs : List Segment := List.empty in
    let done : List Contour := List.empty in
    flatten_go cmds start_point start_point segs done

/// Nowhere yet; a `line_to` before any `move_to` is measured from here, which is
/// what every path API does.
def start_point : Point :=
    let p : Point := { x := 0.0, y := 0.0 } in p

/// The walk's state: `cur` is the subpath's first point (for `close`), `at` the
/// last point, `segs` the subpath's segments (reversed) and `done` the finished
/// contours (reversed).
pub def flatten_go (cmds : List PathCmd) (at : Point) (cur : Point) (segs : List Segment)
    (done : List Contour) : List Contour :=
    match cmds {
        List.empty => finish_subpath segs done,
        List.cons cmd rest => flatten_one rest cmd at cur segs done,
    }

/// One command: emit its segments and continue.
#[terminating]
pub def flatten_one (rest : List PathCmd) (cmd : PathCmd) (at : Point) (cur : Point)
    (segs : List Segment) (done : List Contour) : List Contour :=
    match cmd {
        PathCmd.move_to p =>
            let fresh : List Segment := List.empty in
            flatten_go rest p p fresh (finish_subpath segs done),
        PathCmd.line_to p => flatten_go rest p cur (add_line at p segs) done,
        PathCmd.quad_to c p =>
            let pieces : List Segment := quad_segments at c p in
            flatten_go rest p cur (List.append (List.reverse pieces) segs) done,
        PathCmd.cubic_to c1 c2 p =>
            let pieces : List Segment := cubic_segments at c1 c2 p in
            flatten_go rest p cur (List.append (List.reverse pieces) segs) done,
        PathCmd.close =>
            let closed : List Segment := add_line at cur segs in
            let fresh : List Segment := List.empty in
            flatten_go rest cur cur fresh (finish_subpath closed done),
    }

/// The edge `from -> to`, unless it is a point.
pub def add_line (from : Point) (to : Point) (segs : List Segment) : List Segment :=
    if Bool.and (F64.beq from.x to.x) (F64.beq from.y to.y)
    then segs
    else List.cons (segment from.x from.y to.x to.y) segs

/// Close the subpath in progress onto the finished list. An empty subpath adds
/// nothing, so a `move_to` followed by another `move_to` cannot produce an empty
/// contour.
pub def finish_subpath (segs : List Segment) (done : List Contour) : List Contour :=
    match segs {
        List.empty => done,
        List.cons _ _ =>
            let c : Contour := { segments := List.reverse segs } in
            List.cons c done,
    }

// ═══ Curves ═══

/// A quadratic `from` → `c` → `to`, as `n` straight pieces.
pub def quad_segments (from : Point) (c : Point) (to : Point) : List Segment :=
    let n : I64 := quad_pieces from c to in
    quad_pieces_go from c to n 0i64 List.empty

/// How many pieces a quadratic needs: `ceil(sqrt(deviation / tolerance))`, where
/// the deviation is a quarter of the second difference at the midpoint. Clamped to
/// `[1, max_pieces]`.
pub def quad_pieces (from : Point) (c : Point) (to : Point) : I64 :=
    // The second difference `from - 2c + to`, whose magnitude bounds the
    // deviation from the chord by a quarter.
    let dx : F64 := from.x - 2.0 * c.x + to.x in
    let dy : F64 := from.y - 2.0 * c.y + to.y in
    let dev : F64 := F64.sqrt (dx * dx + dy * dy) / 4.0 in
    pieces_for dev

/// `ceil(sqrt(dev / tolerance))`, clamped.
pub def pieces_for (dev : F64) : I64 :=
    if F64.gt dev tolerance
    then
        let n : F64 := F64.ceil (F64.sqrt (dev / tolerance)) in
        let k : I64 := F64.to_i64 n in
        if I64.gt k max_pieces then max_pieces else if I64.lt k 1i64 then 1i64 else k
    else 1i64

/// Emit the pieces of a quadratic, `i` of `n` at a time.
#[terminating]
def quad_pieces_go (from : Point) (c : Point) (to : Point) (n : I64) (i : I64)
    (acc : List Segment) : List Segment :=
    if I64.lt (I64.sub n 1i64) i
    then List.reverse acc
    else
        let t0 : F64 := I64.to_f64 i / I64.to_f64 n in
        let t1 : F64 := I64.to_f64 (I64.add i 1i64) / I64.to_f64 n in
        let p0 : Point := quad_at from c to t0 in
        let p1 : Point := quad_at from c to t1 in
        quad_pieces_go from c to n (I64.add i 1i64) (List.cons (segment p0.x p0.y p1.x p1.y) acc)

/// The quadratic at parameter `t`, by the Bernstein form (which cannot overshoot
/// the hull the way a naive polynomial does at `t` outside `[0, 1]`).
pub def quad_at (from : Point) (c : Point) (to : Point) (t : F64) : Point :=
    let u : F64 := 1.0 - t in
    let a : F64 := u * u in
    let b : F64 := 2.0 * u * t in
    let d : F64 := t * t in
    let p : Point := { x := a * from.x + b * c.x + d * to.x,
        y := a * from.y + b * c.y + d * to.y } in
    p

/// A cubic `from` → `c1`/`c2` → `to`, as `n` straight pieces.
pub def cubic_segments (from : Point) (c1 : Point) (c2 : Point) (to : Point) : List Segment :=
    let n : I64 := cubic_pieces from c1 c2 to in
    cubic_pieces_go from c1 c2 to n 0i64 List.empty

/// How many pieces a cubic needs. The deviation bound for a cubic is
/// `3/4 * max(|from - 2c1 + c2|, |c1 - 2c2 + to|)`, which is the larger of the two
/// second differences -- using only one of them under-samples an asymmetric curve,
/// which is visible as a flat spot on one side of a glyph's `o`.
pub def cubic_pieces (from : Point) (c1 : Point) (c2 : Point) (to : Point) : I64 :=
    let d1x : F64 := from.x - 2.0 * c1.x + c2.x in
    let d1y : F64 := from.y - 2.0 * c1.y + c2.y in
    let d2x : F64 := c1.x - 2.0 * c2.x + to.x in
    let d2y : F64 := c1.y - 2.0 * c2.y + to.y in
    let m1 : F64 := F64.sqrt (d1x * d1x + d1y * d1y) in
    let m2 : F64 := F64.sqrt (d2x * d2x + d2y * d2y) in
    let worst : F64 := if F64.gt m1 m2 then m1 else m2 in
    pieces_for (worst * 0.75)

#[terminating]
def cubic_pieces_go (from : Point) (c1 : Point) (c2 : Point) (to : Point) (n : I64) (i : I64)
    (acc : List Segment) : List Segment :=
    if I64.lt (I64.sub n 1i64) i
    then List.reverse acc
    else
        let t0 : F64 := I64.to_f64 i / I64.to_f64 n in
        let t1 : F64 := I64.to_f64 (I64.add i 1i64) / I64.to_f64 n in
        let p0 : Point := cubic_at from c1 c2 to t0 in
        let p1 : Point := cubic_at from c1 c2 to t1 in
        cubic_pieces_go from c1 c2 to n (I64.add i 1i64) (List.cons (segment p0.x p0.y p1.x p1.y) acc)

/// The cubic at parameter `t`, by the Bernstein form.
pub def cubic_at (from : Point) (c1 : Point) (c2 : Point) (to : Point) (t : F64) : Point :=
    let u : F64 := 1.0 - t in
    let a : F64 := u * u * u in
    let b : F64 := 3.0 * u * u * t in
    let c : F64 := 3.0 * u * t * t in
    let d : F64 := t * t * t in
    let p : Point := { x := a * from.x + b * c1.x + c * c2.x + d * to.x,
        y := a * from.y + b * c1.y + c * c2.y + d * to.y } in
    p

// ═══ Queries ═══

/// Every segment of every contour, in order.
#[terminating]
pub def all_segments (cs : List Contour) : List Segment :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.append c.segments (all_segments rest),
    }

/// How many contours a command list flattens to.
pub def contour_count (cs : List Contour) : I64 := List.length cs

/// How many segments a command list flattens to. The number a coverage test pins
/// when it cares about the SUBDIVISION rather than the pixels.
#[terminating]
pub def segment_count (cs : List Contour) : I64 :=
    match cs {
        List.empty => 0i64,
        List.cons c rest => I64.add (List.length c.segments) (segment_count rest),
    }
