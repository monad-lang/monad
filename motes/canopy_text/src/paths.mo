/// Outline points -> `PathCmd`, the one place a quadratic becomes a line or a
/// curve.
///
/// `glyf.mo` leaves a contour as a ring of points, each flagged on- or
/// off-curve. Emitting commands from that is a small state machine with two
/// cases that are easy to get wrong:
///
///   * **Two consecutive off-curve points** imply an ON-curve point halfway
///     between them (the TrueType rule). A font relies on this for essentially
///     every curve, so a contour with all-off-curve points still has a well
///     defined outline.
///   * **A contour whose first point is off-curve** has an implied on-curve start
///     at the midpoint of its last and first points. Skipping that rotates the
///     whole glyph by half a segment.
///
/// A `PathCmd.quad_to` is kept as a quadratic rather than converted to cubics:
/// `canopy`'s `PathCmd` carries both forms, a renderer flattens a quadratic in a
/// few multiplies, and converting would lose the exactness a golden outline test
/// depends on.
use canopy_layout {Point}
use lib::glyf {OutlinePoint, Outline}
use canopy_paint {PathCmd}

/// A contour's starting ON-curve point and the segment list that follows it,
/// where the list is the ring rotated so the walk begins at `start` and ends back
/// at it. A `struct` because it is monomorphic with named fields.
pub struct Start {
    point : OutlinePoint,
    segments : List OutlinePoint,
}

/// The `PathCmd`s for a contour list, in font units. One path per contour, all in
/// one list: `fill_path` takes a command list and closes each subpath at its
/// `PathCmd.close`, so a multi-contour glyph (an `o`, an `8`) needs no wrapper.
#[terminating]
pub def contours_to_paths (cs : List (List OutlinePoint)) : List PathCmd :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.append (contour_to_paths c) (contours_to_paths rest),
    }

/// One contour's commands: a `move_to`, its segments, and a `close`. The
/// `let` binds the start before the construction so the `PathCmd` literals have a
/// declared type (a bare constructor inside a `List.append` argument is the shape
/// that mis-lowers).
#[terminating]
def contour_to_paths (c : List OutlinePoint) : List PathCmd :=
    let st : Start := start_of c in
    let open_cmd : PathCmd := PathCmd.move_to (to_point st.point) in
    let close_cmd : PathCmd := PathCmd.close in
    List.cons open_cmd
        (List.append (segments_to_paths st.point st.segments List.empty)
            (List.cons close_cmd List.empty))

/// A `Start` from its two fields.
def start_mk (point : OutlinePoint) (segments : List OutlinePoint) : Start :=
    let s : Start := { point := point, segments := segments } in s

/// Work out where the walk starts: the first on-curve point, or -- if the contour
/// has none at all -- an implied one at the midpoint of the last and first points,
/// with the points rotated so the walk is still contiguous.
///
/// Split into two defs because a `match` nested inside an `if` inside a match arm
/// does not parse: the arm calls `start_off_curve`, which owns the `match` on the
/// last point.
def start_of (c : List OutlinePoint) : Start :=
    match c {
        List.empty => start_mk (OutlinePoint.mk_point 0i64 0i64 true) List.empty,
        List.cons first _ =>
            if first.on
            then start_mk first (ring_after c)
            else start_off_curve c first,
    }

/// A contour whose FIRST point is off-curve: the implied start is the midpoint of
/// the last and first points, and the ring is the contour plus that midpoint, so
/// the walk closes through it.
def start_off_curve (c : List OutlinePoint) (first : OutlinePoint) : Start :=
    match last_of c {
        Option.some last => start_mk (midpoint last first) (List.append c (List.cons first List.empty)),
        Option.none => start_mk first List.empty,
    }

/// `c` without its first point, with the first appended -- the ring rotated by
/// one so the walk resumes after the starting point and closes on it.
#[terminating]
def ring_after (c : List OutlinePoint) : List OutlinePoint :=
    match c {
        List.empty => List.empty,
        List.cons first rest => List.append rest (List.cons first List.empty),
    }

/// The last point of `c`.
#[terminating]
def last_of (c : List OutlinePoint) : Option OutlinePoint :=
    match c {
        List.empty => Option.none,
        List.cons x rest =>
            match last_of rest {
                Option.some y => Option.some y,
                Option.none => Option.some x,
            },
    }

/// The point halfway between `a` and `b`, as integers. TrueType's implied points
/// are exactly the midpoint in font units, so no rounding rule is needed -- but a
/// half-unit would truncate, which is why the arithmetic doubles rather than
/// halves: `(ax + bx) / 2` on odd sums would round down and drift.
def midpoint (a : OutlinePoint) (b : OutlinePoint) : OutlinePoint :=
    let mx : I64 := I64.div (I64.add a.x b.x) 2i64 in
    let my : I64 := I64.div (I64.add a.y b.y) 2i64 in
    OutlinePoint.mk_point mx my true

/// The segments after `start`, emitted as commands. `pending` is the off-curve
/// control point seen since the last on-curve point, if any.
#[terminating]
def segments_to_paths (start : OutlinePoint) (segs : List OutlinePoint) (acc : List PathCmd)
    : List PathCmd :=
    segments_go start start segs acc

/// `from` is the last on-curve point emitted; `control` is the off-curve point
/// seen since, or `from` itself when none was. Three cases per point:
///
///   * on-curve with NO pending control: a straight `line_to`. Getting this wrong
///     is invisible in a fill (a quad whose control equals its start IS the line)
///     and obvious in a stroke or a GPU tessellation, so it is the case a golden on
///     the command KINDS pins.
///   * on-curve with a pending control: a quadratic through it.
///   * off-curve with a control pending: an implied on-curve midpoint, then a
///     quadratic. This is the case that makes a TrueType curve work.
#[terminating]
def segments_go (from : OutlinePoint) (control : OutlinePoint) (segs : List OutlinePoint)
    (acc : List PathCmd) : List PathCmd :=
    match segs {
        List.empty => List.reverse acc,
        List.cons p rest =>
            if p.on
            then
                let cmd : PathCmd :=
                    if same_point control from
                    then PathCmd.line_to (to_point p)
                    else PathCmd.quad_to (to_point control) (to_point p) in
                segments_go p p rest (List.cons cmd acc)
            else
                let implied : OutlinePoint := midpoint control p in
                let cmd : PathCmd := PathCmd.quad_to (to_point control) (to_point implied) in
                segments_go implied p rest (List.cons cmd acc),
    }

/// Whether two outline points are the same location. `on` is ignored: a control
/// point that coincides with the current point draws the same line as no control
/// at all, and comparing only the coordinates keeps the check cheap.
def same_point (a : OutlinePoint) (b : OutlinePoint) : Bool :=
    Bool.and (I64.beq a.x b.x) (I64.beq a.y b.y)

/// A glyph point as a layout `Point`, in font units. Scaling happens in
/// `scale_paths`, so this conversion never loses precision.
def to_point (p : OutlinePoint) : Point :=
    let q : Point := { x := I64.to_f64 p.x, y := I64.to_f64 p.y } in q

/// A whole outline's commands.
pub def outline_paths (o : Outline) : List PathCmd :=
    contours_to_paths (Outline.contours o)

/// `cmds` scaled by `px / units_per_em`. Y is FLIPPED: font units count up from
/// the baseline, screen coordinates count down from the top, and a renderer that
/// forgot would draw every glyph upside down.
pub def scale_paths (cmds : List PathCmd) (px : F64) (units_per_em : I64) : List PathCmd :=
    let k : F64 := px / I64.to_f64 units_per_em in
    List.map (scale_cmd k) cmds

/// One command scaled, with y negated (see `scale_paths`).
def scale_cmd (k : F64) (cmd : PathCmd) : PathCmd :=
    match cmd {
        PathCmd.move_to p => PathCmd.move_to (scale_point k p),
        PathCmd.line_to p => PathCmd.line_to (scale_point k p),
        PathCmd.quad_to c p => PathCmd.quad_to (scale_point k c) (scale_point k p),
        PathCmd.cubic_to c1 c2 p =>
            PathCmd.cubic_to (scale_point k c1) (scale_point k c2) (scale_point k p),
        PathCmd.close => PathCmd.close,
    }

/// One point scaled and y-flipped.
def scale_point (k : F64) (p : Point) : Point :=
    let q : Point := { x := p.x * k, y := 0.0 - p.y * k } in q

/// `cmds` translated by `(dx, dy)`, so a glyph outline can be placed at a
/// baseline without moving the caller's coordinates into the path.
pub def translate_paths (cmds : List PathCmd) (dx : F64) (dy : F64) : List PathCmd :=
    List.map (translate_cmd dx dy) cmds

def translate_cmd (dx : F64) (dy : F64) (cmd : PathCmd) : PathCmd :=
    match cmd {
        PathCmd.move_to p => PathCmd.move_to (shift_point p dx dy),
        PathCmd.line_to p => PathCmd.line_to (shift_point p dx dy),
        PathCmd.quad_to c p => PathCmd.quad_to (shift_point c dx dy) (shift_point p dx dy),
        PathCmd.cubic_to c1 c2 p =>
            PathCmd.cubic_to (shift_point c1 dx dy) (shift_point c2 dx dy) (shift_point p dx dy),
        PathCmd.close => PathCmd.close,
    }

def shift_point (p : Point) (dx : F64) (dy : F64) : Point :=
    let q : Point := { x := p.x + dx, y := p.y + dy } in q

/// A glyph placed ready to draw: `gid`'s outline at `px`, with its origin at
/// `(x, y)` -- the point a caller already knows from shaping.
pub def outline_at (o : Outline) (x : F64) (y : F64) (px : F64) (units_per_em : I64)
    : List PathCmd :=
    translate_paths (scale_paths (outline_paths o) px units_per_em) x y
