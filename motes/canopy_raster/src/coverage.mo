/// Coverage: how much of each pixel a filled path covers.
///
/// ## The rule
///
/// One integral decides everything: **the signed area of the path intersected with
/// the pixel's unit square**, summed over every contour, then `|sum|` clamped to 1.
///
/// That is the non-zero winding rule written as an area. An `o`'s counter is a
/// contour wound the OPPOSITE way, so its contribution is negative and cancels the
/// part of the outer ring it overlaps -- the hole fills as a hole, with no special
/// case anywhere. Two contours wound the same way add instead of cancelling, which
/// is what separates non-zero from even-odd.
///
/// Signed area is also exact: there is no sampling grid, no tolerance and no
/// coverage table. A pixel half covered by a slanted edge gets exactly 0.5.
///
/// ## The one approximation, stated honestly
///
/// Clamping happens ONCE, at the end, so a region where the winding number reaches
/// 2 is counted as double area and then clamped as a whole. A pixel that is half
/// covered inside a doubled region therefore reports 1.0 where the strict rule
/// would say 0.5. FreeType, stb_truetype and tiny-skia all have exactly this
/// behaviour (they accumulate coverage and clamp), and it only shows up for paths
/// that deliberately overlap themselves in the same direction -- which no glyph and
/// no widget shape does. Getting the strict answer per sub-region needs the
/// winding tracked per span, i.e. a full scanline accumulator.
///
/// ## Why clipping and not a scanline accumulator
///
/// The fast classic implementation accumulates signed area into `width + 1` slots
/// along a scanline and prefix-sums them. It is exact and it is what font-rs does,
/// but its correctness rests on attributing each crossing to the right column and
/// reading the prefix sum at the right boundary; being one column off gives a fill
/// that is right in area and shifted by a pixel. That is hard to review. Clipping
/// each contour to the pixel and taking a shoelace sum has no such subtlety: the
/// answer is the area by construction, and a reviewer can check one pixel by hand.
/// It costs more per pixel, which this renderer accepts deliberately -- the plan's
/// measured constraint is that a damage rect bounds per-frame work.
use canopy_layout {Point, Rect}
use lib::flatten {Segment, Contour, flatten}
use lib::buffer {Canvas, Canvas.blend, Canvas.width, clamp_i64}
use canopy_paint {PathCmd, Color, Color.to_bytes, ColorBytes}

/// A half-plane to clip against: `x >= edge` / `x <= edge` for a vertical axis, or
/// the same for `y`.
///
/// A VALUE rather than a pair of closures: the clip walk needs the test and the
/// crossing builder at every edge, and rebuilding them from a captured ring (the
/// first thing tried here) is exactly the sort of thing that looks like it works
/// until a shape needs a crossing that is not on the axis it was built for.
///
/// `vertical` is `true` for `x = edge`, `false` for `y = edge`; `keep_below` is
/// `true` for the `<=` side.
pub struct ClipAxis {
    vertical : Bool,
    edge : F64,
    keep_below : Bool,
}

/// A clip half-plane.
pub def clip_edge (vertical : Bool) (edge : F64) (keep_below : Bool) : ClipAxis :=
    let a : ClipAxis := { vertical := vertical, edge := edge, keep_below := keep_below } in a

/// One closed ring of points, in device pixels.
pub struct Ring {
    points : List Point,
}

/// A set of rings: the contours of one path.
pub struct Rings {
    rings : List Ring,
}

/// A `Ring` holding `points`.
pub def ring (points : List Point) : Ring :=
    let r : Ring := { points := points } in r

/// A `Rings` holding `rs`.
pub def rings (rs : List Ring) : Rings :=
    let r : Rings := { rings := rs } in r

// ═══ Area of a ring ═══

/// The ring's signed area: `sum of (x_i * y_{i+1} - x_{i+1} * y_i) / 2`, closed back
/// onto the first point.
///
/// The accumulator holds `2 * area` while it walks and is halved once at the end,
/// which keeps the running value exact for the pixel-sized coordinates a rasterizer
/// uses. It is a running sum rather than a closed-form expression so a self-crossing
/// ring still gets the right integral: the shoelace sum IS the integral of the
/// winding number over the plane.
pub def signed_area (ring : List Point) : F64 :=
    match ring {
        List.empty => 0.0,
        List.cons first rest => shoelace rest first first 0.0,
    }

/// The ring's accumulated shoelace sum. `first` is where the walk started, so the
/// last point can close back onto it; `prev` is the point before the one being read.
#[terminating]
def shoelace (ring : List Point) (first : Point) (prev : Point) (acc : F64) : F64 :=
    match ring {
        List.empty => (acc + (prev.x * first.y - first.x * prev.y)) / 2.0,
        List.cons p rest => shoelace rest first p (acc + (prev.x * p.y - p.x * prev.y)),
    }

// ═══ Clipping a ring to a half-plane ═══

/// Whether `p` is on the kept side of `a`.
pub def ClipAxis.inside (a : ClipAxis) (p : Point) : Bool :=
    let coord : F64 := if a.vertical then p.x else p.y in
    if a.keep_below then F64.gt a.edge coord else F64.gt coord a.edge

/// Where `prev -> cur` crosses `a`. The caller guarantees the edge really crosses,
/// so a zero denominator here would mean a caller bug rather than a case to absorb.
pub def ClipAxis.meet (a : ClipAxis) (prev : Point) (cur : Point) : Point :=
    if a.vertical
    then
        let dx : F64 := cur.x - prev.x in
        let t : F64 := if F64.beq dx 0.0 then 0.0 else (a.edge - prev.x) / dx in
        let p : Point := { x := a.edge, y := prev.y + (cur.y - prev.y) * t } in
        p
    else
        let dy : F64 := cur.y - prev.y in
        let t : F64 := if F64.beq dy 0.0 then 0.0 else (a.edge - prev.y) / dy in
        let p : Point := { x := prev.x + (cur.x - prev.x) * t, y := a.edge } in
        p

/// Keep the part of `ring` on `a`'s kept side, by Sutherland-Hodgman.
///
/// The ring is CLOSED, so the walk starts from its last point and the first edge
/// considered is (last, first) -- the edge a naive first-to-last walk misses, and
/// whose absence leaves the clipped ring open at exactly one corner.
pub def clip_axis (ring : List Point) (a : ClipAxis) : List Point :=
    match ring {
        List.empty => List.empty,
        List.cons _ _ => clip_walk ring a (last_point ring) ring List.empty,
    }

/// Nowhere, for an empty ring.
pub def nowhere : Point :=
    let p : Point := { x := 0.0, y := 0.0 } in p

/// The ring's last point.
#[terminating]
pub def last_point (ring : List Point) : Point :=
    match ring {
        List.empty => nowhere,
        List.cons x rest =>
            match rest {
                List.empty => x,
                List.cons _ _ => last_point rest,
            },
    }

/// The pair walk: `prev` is the point before `cur`, `acc` collects the kept
/// vertices (reversed).
#[terminating]
def clip_walk (ring : List Point) (a : ClipAxis) (prev : Point) (rest : List Point)
    (acc : List Point) : List Point :=
    match rest {
        List.empty => List.reverse acc,
        List.cons cur tail => clip_walk ring a cur tail (clip_pair a prev cur acc),
    }

/// Keep `prev -> cur`'s contribution: both inside keeps `cur`; both outside keeps
/// nothing; crossing in keeps the intersection then `cur`; crossing out keeps only
/// the intersection. The asymmetry is what makes the clipped ring stay closed.
pub def clip_pair (a : ClipAxis) (prev : Point) (cur : Point) (acc : List Point) : List Point :=
    let pin : Bool := ClipAxis.inside a prev in
    let cin : Bool := ClipAxis.inside a cur in
    if cin
    then if pin then List.cons cur acc else List.cons cur (List.cons (ClipAxis.meet a prev cur) acc)
    else if pin
    then List.cons (ClipAxis.meet a prev cur) acc
    else acc

// ═══ One pixel's coverage ═══

/// The signed area of `ring` inside the pixel at `(px, py)`: four clips, one
/// shoelace.
pub def pixel_area (ring : List Point) (px : F64) (py : F64) : F64 :=
    let right : F64 := px + 1.0 in
    let bottom : F64 := py + 1.0 in
    let a : List Point := clip_axis ring (clip_edge true px false) in
    let b : List Point := clip_axis a (clip_edge true right true) in
    let c : List Point := clip_axis b (clip_edge false py false) in
    let d : List Point := clip_axis c (clip_edge false bottom true) in
    signed_area d

/// The coverage of the pixel at `(px, py)`: the absolute summed signed area, clamped
/// to `[0, 1]`.
pub def pixel_coverage (contours : Rings) (px : F64) (py : F64) : F64 :=
    let total : F64 := F64.abs (area_sum contours px py) in
    if F64.gt total 1.0 then 1.0 else total

/// The summed signed area of every contour inside one pixel.
#[terminating]
def area_sum (contours : Rings) (px : F64) (py : F64) : F64 :=
    match contours.rings {
        List.empty => 0.0,
        List.cons r rest => pixel_area r.points px py + area_sum (rings rest) px py,
    }

// ═══ The row-hoisted walk ═══
//
// `pixel_coverage` above clips every contour to the pixel FOUR times: `x >= px`,
// `x <= px + 1`, `y >= py`, `y <= py + 1`. Two of those -- the two `y` planes -- are
// the same for every pixel in a row, so a fill that walks a row left to right was
// recomputing them once per column.
//
// This is the measured hot path of the whole renderer: a 720x560 frame builds 111
// distinct glyph masks covering ~9 300 pixels, and that one pass costs ~240 ms
// (`scripts/check-canopy-bench.sh`'s `mask1_ms`) because each of those pixels ran all
// four clips on every contour. Hoisting the row clip halves the clips and removes
// half the point-list allocation.
//
// What this does NOT do is change the rule: `row_rings` is the same Sutherland-Hodgman
// clip the four-pass form applies, just done once per row instead of once per pixel,
// and `row_coverage` then finishes with the two `x` planes. The area is still the
// exact signed area of the intersection, so the anti-aliasing does not move -- and
// `scripts/check-canopy-snapshots.sh --check` is what proves it, byte for byte.

/// Every contour clipped to the row `[py, py + 1)` -- the two clips that do not depend
/// on the column. A caller walking a row builds this once and calls `row_coverage` per
/// pixel.
#[terminating]
pub def row_rings (contours : Rings) (py : F64) : Rings :=
    match contours.rings {
        List.empty => rings List.empty,
        List.cons r rest =>
            let top : List Point := clip_axis r.points (clip_edge false py false) in
            let here : Ring := ring (clip_axis top (clip_edge false (py + 1.0) true)) in
            let more : Rings := row_rings (rings rest) py in
            rings (List.cons here more.rings),
    }

/// Each contour's `(min y, max y)`, computed ONCE for a whole mask build.
///
/// A contour with no points gets `(0, 0)`, which meets no row; an empty contour was
/// already contributing nothing, so that is the same answer by a cheaper route.
///
/// ## Why the extents are hoisted rather than tested per row
///
/// `clip_axis` walks EVERY point of a contour to discover that it lies entirely above or
/// below the row -- for a glyph whose contours each span a few rows of a much taller mask,
/// that is the same points walked again for every row the contour cannot reach.
///
/// But the obvious fix does not work, and it is worth recording because the X-axis
/// version of this idea was measured and reverted for the same reason: computing the
/// extent *inside* `row_rings` costs a full point walk per row, so the test costs what
/// the clip costs. MEASURED on a 28 px glyph (2 contours, 21 rows, 200 walks):
/// today 39.3 ms, extent-per-row 44.9 ms (**14% slower**), extents-hoisted 24.5 ms
/// (**38% faster**). So the only version that pays is this one: one pass per glyph,
/// then two float compares per (row, contour).
#[terminating]
pub def ring_extents (contours : Rings) : List (Pair F64 F64) :=
    match contours.rings {
        List.empty => List.empty,
        List.cons r rest =>
            match ring_y_extent r.points {
                Option.none => List.cons (Pair.pair 0.0 0.0) (ring_extents (rings rest)),
                Option.some e => List.cons e (ring_extents (rings rest)),
            },
    }

/// A ring's `(min y, max y)`, or `none` for an empty point list.
#[terminating]
pub def ring_y_extent (ps : List Point) : Option (Pair F64 F64) :=
    match ps {
        List.empty => Option.none,
        List.cons p rest =>
            match ring_y_extent rest {
                Option.none => Option.some (Pair.pair p.y p.y),
                Option.some e =>
                    Option.some (Pair.pair (F64.min e.first p.y) (F64.max e.second p.y)),
            },
    }

/// Whether a contour spanning `[lo, hi]` on y can meet the row `[py, py + 1)`: the
/// half-open test, so an edge exactly on a row boundary belongs to the row below it and
/// to no other -- the same convention `clip_edge false py false` uses.
pub def meets_row (lo : F64) (hi : F64) (py : F64) : Bool :=
    Bool.and (F64.gt hi py) (F64.gt (py + 1.0) lo)

/// `row_rings`, given `ring_extents contours` computed once: contours that cannot meet
/// the row are skipped instead of clipped.
///
/// Identical output to `row_rings`: a contour `meets_row` rejects is one whose every
/// point is on the far side of a clip plane, and `clip_axis` returns the empty list for
/// exactly those. `test_row_rings_with_matches_row_rings` pins that as a differential
/// over real glyphs.
#[terminating]
pub def row_rings_with (contours : Rings) (es : List (Pair F64 F64)) (py : F64) : Rings :=
    match contours.rings {
        List.empty => rings List.empty,
        List.cons r rest =>
            match es {
                List.empty => rings List.empty,
                List.cons e more =>
                    let tail : Rings := row_rings_with (rings rest) more py in
                    if meets_row e.first e.second py
                    then
                        let top : List Point := clip_axis r.points (clip_edge false py false) in
                        let here : Ring := ring (clip_axis top (clip_edge false (py + 1.0) true)) in
                        rings (List.cons here tail.rings)
                    else rings (List.cons (ring List.empty) tail.rings),
            },
    }

/// The coverage of the pixel at `(px, py)` given the row already clipped to
/// `[py, py + 1)`: the two remaining `x` clips, then the same clamped absolute sum.
pub def row_coverage (row : Rings) (px : F64) : F64 :=
    let total : F64 := F64.abs (row_area_sum row px) in
    if F64.gt total 1.0 then 1.0 else total

/// The summed signed area of every row-clipped contour inside one column.
#[terminating]
def row_area_sum (row : Rings) (px : F64) : F64 :=
    match row.rings {
        List.empty => 0.0,
        List.cons r rest =>
            let right : F64 := px + 1.0 in
            let a : List Point := clip_axis r.points (clip_edge true px false) in
            let b : List Point := clip_axis a (clip_edge true right true) in
            signed_area b + row_area_sum (rings rest) px,
    }

// ═══ Rings ═══
//
// A ring is a closed point list and a set of rings is their list. Both are wrapped
// rather than spelled `List (List Point)` because a nested-list PARAMETER does not
// parse (`def f (xs : (List (List Point)))` is rejected at the `if` that follows),
// and because a name makes the coverage functions readable at their call sites.

/// The rings' point lists, in order.
#[terminating]
pub def Rings.to_lists (rs : Rings) : List (List Point) :=
    match rs.rings {
        List.empty => List.empty,
        List.cons r rest => List.cons r.points (Rings.to_lists (rings rest)),
    }

/// How many rings.
pub def Rings.count (rs : Rings) : I64 := List.length rs.rings

// ═══ Filling ═══

/// The rings a command list describes, in device pixels.
///
/// A `Contour` is already a list of segments, so the ring is its segment endpoints
/// in order; using the flattened segments rather than the original points means a
/// curve's ring is the polyline that replaced it, which is the shape the coverage
/// integral is defined over.
pub def rings_of (cmds : List PathCmd) : Rings :=
    let cs : List Contour := flatten cmds in
    rings_of_contours cs

/// The rings AND the whole-pixel bounds, from ONE flatten.
///
/// `glyph_mask` needs both -- the bounds size the mask it allocates, the rings are what
/// it walks coverage over -- and asking for them separately flattened the same command
/// list twice. Measured on real glyphs at 16 px: `bounds_of` 205 ns and `rings_of`
/// 175 ns per glyph, so the second flatten was ~22% of a glyph mask's ~800 ns, paid for
/// nothing. This is the same two calls' bodies over one `flatten` result, so the answer
/// is identical by construction rather than by review.
pub def rings_and_bounds_of (cmds : List PathCmd)
    : Pair (Rings) (Pair (Pair I64 I64) (Pair I64 I64)) :=
    let cs : List Contour := flatten cmds in
    Pair.pair (rings_of_contours cs) (bounds_of_segments (all_of cs))

/// The whole-pixel bounds of an already-flattened contour list, so a caller that also
/// wants the rings does not flatten twice.
pub def bounds_of_contours (cs : List Contour) : Pair (Pair I64 I64) (Pair I64 I64) :=
    bounds_of_segments (all_of cs)

/// The rings of an already-flattened contour list.
pub def rings_of_flattened (cs : List Contour) : Rings := rings_of_contours cs

#[terminating]
def rings_of_contours (cs : List Contour) : Rings :=
    match cs {
        List.empty => rings List.empty,
        List.cons c rest =>
            let r : Ring := ring (ring_of_segments c.segments) in
            let more : Rings := rings_of_contours rest in
            rings (List.cons r more.rings),
    }

/// A contour's ring: each segment's start point, in order. The final point is
/// implied by the closing edge, which `signed_area` adds.
#[terminating]
def ring_of_segments (segs : List Segment) : List Point :=
    match segs {
        List.empty => List.empty,
        List.cons s rest => List.cons (point_at s.x0 s.y0) (ring_of_segments rest),
    }

/// A `Point` from two coordinates.
pub def point_at (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

/// Fill `cmds` with `col` over every column of the rows `[y0, y1)`.
///
/// The whole-width form, kept for callers and tests that have only row bounds.
/// A caller that knows the shape's columns should use `fill_path_region`: the
/// coverage rule is exact but it costs one walk of every edge PER PIXEL, so the
/// columns outside the shape's bounding box are pure waste.
pub def fill_path (c : Canvas) (cmds : List PathCmd) (col : Color) (y0 : I64) (y1 : I64)
    : IO Unit :=
    fill_path_region c cmds col 0i64 y0 (Canvas.width c) y1

/// Fill `cmds` with `col` over `[x0, x1) × [y0, y1)`, blending only what the
/// shape covers.
///
/// The bounds come from the caller (the shape's own extent clipped to the canvas),
/// so a fill never walks a pixel the shape cannot reach. This is what makes a
/// rounded card cheap: its interior is filled as whole rects, and only the corner
/// squares ever reach this walk.
pub def fill_path_region (c : Canvas) (cmds : List PathCmd) (col : Color)
    (x0 : I64) (y0 : I64) (x1 : I64) (y1 : I64) : IO Unit :=
    let rs : Rings := rings_of cmds in
    let px : ColorBytes := Color.to_bytes col in
    let cx0 : I64 := clamp_i64 x0 0i64 (Canvas.width c) in
    let cy0 : I64 := clamp_i64 y0 0i64 (Canvas.height c) in
    let cx1 : I64 := clamp_i64 x1 0i64 (Canvas.width c) in
    let cy1 : I64 := clamp_i64 y1 0i64 (Canvas.height c) in
    fill_rows c rs px cx0 cy0 cx1 cy1

#[terminating]
def fill_rows (c : Canvas) (rs : Rings) (px : ColorBytes) (x0 : I64) (y0 : I64)
    (x1 : I64) (y1 : I64) : IO Unit :=
    if I64.lt (I64.sub y1 1i64) y0
    then IO.pure Unit.unit
    else do {
        let _ <- fill_cols c rs px y0 x0 x1;
        fill_rows c rs px x0 (I64.add y0 1i64) x1 y1
    }

/// One row: clip the contours to the row ONCE, then walk the columns.
///
/// `row_rings`' note has the reasoning -- the two `y` planes do not depend on the
/// column -- and the differential test that pins this form to the four-clip walk's
/// bytes.
#[terminating]
def fill_cols (c : Canvas) (rs : Rings) (px : ColorBytes) (row : I64) (x : I64)
    (x1 : I64) : IO Unit :=
    if I64.lt (I64.sub x1 1i64) x
    then IO.pure Unit.unit
    else do {
        let clipped : Rings := row_rings rs (I64.to_f64 row);
        fill_cols_row c clipped px row x x1
    }

#[terminating]
def fill_cols_row (c : Canvas) (clipped : Rings) (px : ColorBytes) (row : I64) (x : I64)
    (x1 : I64) : IO Unit :=
    if I64.lt (I64.sub x1 1i64) x
    then IO.pure Unit.unit
    else do {
        let cov : F64 := row_coverage clipped (I64.to_f64 x);
        let _ <- Canvas.blend c x row px cov;
        fill_cols_row c clipped px row (I64.add x 1i64) x1
    }

// ═══ Bounds ═══

/// The rows and columns a command list spans, as `(x0, y0, x1, y1)` whole pixels:
/// the floor of the top-left and the ceil of the bottom-right, so a partially
/// covered first and last row and column are both included.
pub def bounds_of (cmds : List PathCmd) : Pair (Pair I64 I64) (Pair I64 I64) :=
    bounds_of_segments (all_of (flatten cmds))

#[terminating]
def all_of (cs : List Contour) : List Segment :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.append c.segments (all_of rest),
    }

/// The whole-pixel bounds of a segment list.
pub def bounds_of_segments (segs : List Segment) : Pair (Pair I64 I64) (Pair I64 I64) :=
    let min_x : F64 := fold_min_x segs segs in
    let max_x : F64 := fold_max_x segs segs in
    let min_y : F64 := fold_min_y segs segs in
    let max_y : F64 := fold_max_y segs segs in
    Pair.pair (Pair.pair (F64.to_i64 (F64.floor min_x)) (F64.to_i64 (F64.floor min_y)))
        (Pair.pair (F64.to_i64 (F64.ceil max_x)) (F64.to_i64 (F64.ceil max_y)))

/// The leftmost x in `segs`, or 0 for an empty list.
#[terminating]
def fold_min_x (segs : List Segment) (all : List Segment) : F64 :=
    let _ : List Segment := all in
    match segs {
        List.empty => 0.0,
        List.cons s rest =>
            let own : F64 := F64.min s.x0 s.x1 in
            let tail : F64 := fold_min_x rest all in
            match rest {
                List.empty => own,
                List.cons _ _ => if F64.gt tail own then own else tail,
            },
    }

/// The rightmost x in `segs`, or 0 for an empty list.
#[terminating]
def fold_max_x (segs : List Segment) (all : List Segment) : F64 :=
    let _ : List Segment := all in
    match segs {
        List.empty => 0.0,
        List.cons s rest =>
            let own : F64 := F64.max s.x0 s.x1 in
            let tail : F64 := fold_max_x rest all in
            match rest {
                List.empty => own,
                List.cons _ _ => if F64.gt own tail then own else tail,
            },
    }

/// The topmost y in `segs`, or 0 for an empty list.
#[terminating]
def fold_min_y (segs : List Segment) (all : List Segment) : F64 :=
    let _ : List Segment := all in
    match segs {
        List.empty => 0.0,
        List.cons s rest =>
            let own : F64 := F64.min s.y0 s.y1 in
            let tail : F64 := fold_min_y rest all in
            match rest {
                List.empty => own,
                List.cons _ _ => if F64.gt tail own then own else tail,
            },
    }

/// The bottommost y in `segs`, or 0 for an empty list.
#[terminating]
def fold_max_y (segs : List Segment) (all : List Segment) : F64 :=
    let _ : List Segment := all in
    match segs {
        List.empty => 0.0,
        List.cons s rest =>
            let own : F64 := F64.max s.y0 s.y1 in
            let tail : F64 := fold_max_y rest all in
            match rest {
                List.empty => own,
                List.cons _ _ => if F64.gt own tail then own else tail,
            },
    }

/// Clamp a `(x0, y0, x1, y1)` bound into a canvas, so a fill never walks outside
/// the surface.
pub def clamp_bounds (b : Pair (Pair I64 I64) (Pair I64 I64)) (c : Canvas)
    : Pair (Pair I64 I64) (Pair I64 I64) :=
    match b {
        Pair.pair tl br =>
            match tl {
                Pair.pair x0 y0 =>
                    match br {
                        Pair.pair x1 y1 =>
                            Pair.pair
                                (Pair.pair (clamp_i64 x0 0i64 (I64.sub (Canvas.width c) 1i64))
                                    (clamp_i64 y0 0i64 (I64.sub (Canvas.height c) 1i64)))
                                (Pair.pair (clamp_i64 x1 0i64 (Canvas.width c))
                                    (clamp_i64 y1 0i64 (Canvas.height c))),
                    },
            },
    }

/// A `Rect`'s rows and columns as the same `(x0, y0, x1, y1)` form.
pub def bounds_of_rect (r : Rect) : Pair (Pair I64 I64) (Pair I64 I64) :=
    Pair.pair (Pair.pair (F64.to_i64 (F64.floor r.x)) (F64.to_i64 (F64.floor r.y)))
        (Pair.pair (F64.to_i64 (F64.ceil (r.x + r.width))) (F64.to_i64 (F64.ceil (r.y + r.height))))

/// The first and second halves of a bounds pair, for a caller that wants them apart.
pub def bounds_x0 (b : Pair (Pair I64 I64) (Pair I64 I64)) : I64 :=
    match b {
        Pair.pair tl br =>
            match tl {
                Pair.pair x0 y0 => x0,
            },
    }

pub def bounds_y0 (b : Pair (Pair I64 I64) (Pair I64 I64)) : I64 :=
    match b {
        Pair.pair tl br =>
            match tl {
                Pair.pair x0 y0 => y0,
            },
    }

pub def bounds_x1 (b : Pair (Pair I64 I64) (Pair I64 I64)) : I64 :=
    match b {
        Pair.pair tl br =>
            match br {
                Pair.pair x1 y1 => x1,
            },
    }

pub def bounds_y1 (b : Pair (Pair I64 I64) (Pair I64 I64)) : I64 :=
    match b {
        Pair.pair tl br =>
            match br {
                Pair.pair x1 y1 => y1,
            },
    }
