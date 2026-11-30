/// The shape fast paths, and the one stroke rule.
///
/// Two layers live here:
///
///   * **Direct fills** for shapes whose coverage is 0 or 1 on every pixel they
///     touch -- an axis-aligned rect on whole pixel boundaries, and a solid
///     rounded rect's interior. These write the colour without touching the
///     coverage integrator, which is what makes a widget frame (mostly box edges
///     and background patches) cheap.
///   * **Path fills** for everything else: a fractional rect, a rounded corner, a
///     glyph. They build `PathCmd`s and hand them to `coverage.fill_path`, so
///     there is exactly one anti-aliasing rule in the renderer.
///
/// ## Strokes
///
/// A stroke is four filled rects (axis-aligned) or, for a rounded rect, four
/// annulus segments approximated by the same corner arcs. Doing it as fills rather
/// than as line segments means a stroke gets the same coverage rule as a fill --
/// no separate "thick line" rasterizer to keep consistent.
///
/// A stroke is drawn INSIDE the shape's bounds: the rectangle `r` is the outer
/// edge and the stroke's width goes inward. That is what a widget's border wants
/// (a 1 px border on a 40 px button leaves 38 px of content) and it avoids the
/// half-pixel bleed a centred stroke would need the caller to compensate for.
use canopy_layout {Point, Rect, Rect.intersect}
use lib::segments {join8}
use canopy_paint {PathCmd, Color}
use lib::buffer {Canvas, Canvas.fill_pixels, clamp_i64}
use lib::coverage {
    fill_path_region, point_at, bounds_of_rect, bounds_x0, bounds_y0, bounds_x1, bounds_y1,
    clamp_bounds,
}
use canopy_paint {Color.to_bytes, ColorBytes}

/// How many straight pieces an arc is flattened into. Four per corner at any radius
/// up to ~8 px, scaling with the radius beyond that: a corner is a quarter circle,
/// and eight pieces of a 45-degree arc are already indistinguishable at widget
/// sizes. `arc_pieces` derives the count, so a 200 px radius card does not get a
/// visibly faceted corner.
pub def arc_segments : I64 := 4i64

/// The pieces for a corner of `radius`: at least `arc_segments`, and one per 2 px of
/// radius beyond that.
pub def arc_pieces (radius : F64) : I64 :=
    let by_size : I64 := F64.to_i64 (F64.ceil (radius / 2.0)) in
    if I64.gt by_size arc_segments then by_size else arc_segments

// ═══ Rectangles ═══

/// Whether `r`'s four edges are whole pixels. When they are, every pixel inside is
/// fully covered and every pixel outside is empty, so the direct fill is EXACT --
/// not an approximation of the coverage integral.
pub def is_whole (r : Rect) : Bool :=
    Bool.and (is_int r.x) (Bool.and (is_int r.y) (Bool.and (is_int r.width) (is_int r.height)))

/// Whether `v` is a whole number. Written through `F64.floor` rather than an integer
/// cast so a huge value cannot overflow into a false match.
pub def is_int (v : F64) : Bool := F64.beq v (F64.floor v)

/// Fill `r` with `col`, exactly when it is whole-pixel and through the coverage
/// integrator when it is not.
pub def fill_rect (c : Canvas) (r : Rect) (col : Color) : IO Unit :=
    if is_whole r
    then
        let px : ColorBytes := Color.to_bytes col in
        let x0 : I64 := F64.to_i64 r.x in
        let y0 : I64 := F64.to_i64 r.y in
        let x1 : I64 := F64.to_i64 (r.x + r.width) in
        let y1 : I64 := F64.to_i64 (r.y + r.height) in
        Canvas.fill_pixels c (clamp_i64 x0 0i64 (Canvas.width c)) (clamp_i64 y0 0i64 (Canvas.height c))
            (clamp_i64 x1 0i64 (Canvas.width c)) (clamp_i64 y1 0i64 (Canvas.height c)) px
    else fill_path_bounds c (rect_cmds r 0.0) col (bounds_of_rect r)

/// Fill a rounded rect: every pixel the shape covers COMPLETELY is written
/// directly, and only the boundary band goes through the coverage walk.
///
/// Fractional geometry is the normal case -- a card's `y` is a measured text
/// height -- so the decomposition is in whole PIXELS. The integer interior is
/// row-filled; the fractional first/last row and column and the four corner
/// squares are the only pixels that reach `pixel_coverage`. A 688x250 card with
/// radius 6 used to walk ~172k coverage pixels per frame (measured: ~2.1 s of a
/// 2.9 s frame); now it is four small corner walks plus a one-pixel rim.
///
/// Every pixel written by the direct fill is covered at exactly 1.0, so the
/// bytes are the same the blend would have produced. `clip` is the region the
/// caller may paint (the renderer's clip rect); the SHAPE is always the original
/// `r`, so a half-off-screen card keeps its rounded corners.
///
/// Shapes with no straight middle -- a pill whose radius is half its width or
/// height -- cannot be partitioned this way and fall back to the full coverage
/// walk; those are small by construction (a knob, a radio dot).
pub def fill_rounded_rect (c : Canvas) (r : Rect) (radius : F64) (col : Color)
    (clip : Rect) : IO Unit :=
    let px : ColorBytes := Color.to_bytes col in
    let clamped : F64 := F64.min radius (F64.min (r.width / 2.0) (r.height / 2.0)) in
    let rad : F64 := if F64.gt 0.0 clamped then 0.0 else clamped in
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    // The straight middle, in whole pixels: the core column and the side rows.
    let cx : I64 := F64.to_i64 (F64.ceil (x0 + rad)) in
    let cw : I64 := F64.to_i64 (F64.floor (x1 - rad)) in
    let cy : I64 := F64.to_i64 (F64.ceil (y0 + rad)) in
    let ch : I64 := F64.to_i64 (F64.floor (y1 - rad)) in
    if Bool.not (opaque px)
    then fill_path_bounds c (rounded_cmds r rad) col (bounds_of_rect (Rect.intersect r clip))
    else if Bool.or (I64.gt cx cw) (I64.gt cy ch)
    then fill_path_bounds c (rounded_cmds r rad) col (bounds_of_rect (Rect.intersect r clip))
    else
        // The rect's pixel box, and the whole-pixel interior inside it.
        let ix0 : I64 := F64.to_i64 (F64.floor x0) in
        let ix1 : I64 := F64.to_i64 (F64.ceil x1) in
        let iy0 : I64 := F64.to_i64 (F64.floor y0) in
        let iy1 : I64 := F64.to_i64 (F64.ceil y1) in
        let fx0 : I64 := F64.to_i64 (F64.ceil x0) in
        let fx1 : I64 := F64.to_i64 (F64.floor x1) in
        let fy0 : I64 := F64.to_i64 (F64.ceil y0) in
        let fy1 : I64 := F64.to_i64 (F64.floor y1) in
        let cmds : List PathCmd := rounded_cmds r rad in
        do {
            // Fully covered: the middle column, then the straight side bands.
            let _ <- fill_px c cx fy0 cw fy1 clip col;
            let _ <- fill_px c fx0 cy cx ch clip col;
            let _ <- fill_px c cw cy fx1 ch clip col;
            // Boundary: four corner squares, then the fractional rim.
            let _ <- fill_cov c cmds ix0 iy0 cx cy clip col;
            let _ <- fill_cov c cmds cw iy0 ix1 cy clip col;
            let _ <- fill_cov c cmds ix0 ch cx iy1 clip col;
            let _ <- fill_cov c cmds cw ch ix1 iy1 clip col;
            let _ <- fill_cov c cmds cx iy0 cw fy0 clip col;
            let _ <- fill_cov c cmds cx fy1 cw iy1 clip col;
            let _ <- fill_cov c cmds ix0 cy fx0 ch clip col;
            fill_cov c cmds fx1 cy ix1 ch clip col
        }

/// Whether a colour writes the same bytes whether it is blended or copied.
///
/// The row fill OVERWRITES the destination, which is what a fully covered pixel
/// needs; a translucent source has to composite over what is underneath, so it
/// takes the coverage walk instead. Selection highlights are the common
/// translucent fill, and they are small.
def opaque (px : ColorBytes) : Bool :=
    I64.beq (U8.to_i64 px.a) 255i64

/// Write every pixel of the whole-pixel region `[x0, x1) × [y0, y1)`, clipped
/// to `clip` and the canvas. The region is fully covered by construction.
def fill_px (c : Canvas) (x0 : I64) (y0 : I64) (x1 : I64) (y1 : I64) (clip : Rect)
    (col : Color) : IO Unit :=
    let cb : Pair (Pair I64 I64) (Pair I64 I64) := bounds_of_rect clip in
    let ax0 : I64 := clamp_i64 (px_max x0 (bounds_x0 cb)) 0i64 (Canvas.width c) in
    let ay0 : I64 := clamp_i64 (px_max y0 (bounds_y0 cb)) 0i64 (Canvas.height c) in
    let ax1 : I64 := clamp_i64 (px_min x1 (bounds_x1 cb)) 0i64 (Canvas.width c) in
    let ay1 : I64 := clamp_i64 (px_min y1 (bounds_y1 cb)) 0i64 (Canvas.height c) in
    if Bool.or (I64.lt (I64.sub ax1 ax0) 1i64) (I64.lt (I64.sub ay1 ay0) 1i64)
    then IO.pure Unit.unit
    else Canvas.fill_pixels c ax0 ay0 ax1 ay1 (Color.to_bytes col)

/// The coverage walk for one boundary region of a rounded rect.
def fill_cov (c : Canvas) (cmds : List PathCmd) (x0 : I64) (y0 : I64) (x1 : I64) (y1 : I64)
    (clip : Rect) (col : Color) : IO Unit :=
    let cb : Pair (Pair I64 I64) (Pair I64 I64) := bounds_of_rect clip in
    let ax0 : I64 := px_max x0 (bounds_x0 cb) in
    let ay0 : I64 := px_max y0 (bounds_y0 cb) in
    let ax1 : I64 := px_min x1 (bounds_x1 cb) in
    let ay1 : I64 := px_min y1 (bounds_y1 cb) in
    if Bool.or (I64.lt (I64.sub ax1 ax0) 1i64) (I64.lt (I64.sub ay1 ay0) 1i64)
    then IO.pure Unit.unit
    else fill_path_region c cmds col ax0 ay0 ax1 ay1

/// `a` or `b`, whichever is larger.
def px_max (a : I64) (b : I64) : I64 := if I64.lt a b then b else a

/// `a` or `b`, whichever is smaller.
def px_min (a : I64) (b : I64) : I64 := if I64.lt b a then b else a

/// A rectangle's outline as one closed `PathCmd` contour, its corners rounded by
/// `radius`.
pub def rect_cmds (r : Rect) (radius : F64) : List PathCmd :=
    rounded_cmds r radius

/// A rounded rectangle: four straight edges joined by four quarter arcs.
///
/// A zero radius degenerates to the four-corner polygon (a `line_to` per corner and
/// a `close`), which is what a square-cornered box wants and what keeps `rect_cmds`
/// a single function.
pub def rounded_cmds (r : Rect) (radius : F64) : List PathCmd :=
    let rad : F64 := F64.min radius (F64.min (r.width / 2.0) (r.height / 2.0)) in
    if F64.gt 0.0 rad
    then square_cmds r
    else if F64.beq rad 0.0
    then square_cmds r
    else rounded_walk r rad

/// The plain four-corner outline.
pub def square_cmds (r : Rect) : List PathCmd :=
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    List.append
        (List.cons (PathCmd.move_to (point_at x0 y0))
            (List.cons (PathCmd.line_to (point_at x1 y0))
                (List.cons (PathCmd.line_to (point_at x1 y1))
                    (List.cons (PathCmd.line_to (point_at x0 y1)) List.empty))))
        (List.cons PathCmd.close List.empty)

/// The rounded outline: arc from the top edge's right end around to the right edge,
/// then the bottom-right, bottom-left and top-left corners, with the straight edges
/// between them.
///
/// The order is CLOCKWISE, which is the direction a filled `PathCmd` list must wind
/// for the non-zero rule to treat it as solid. A counter-clockwise build fills the
/// same shape here (the rule uses the absolute sum for a single ring) but would
/// invert the meaning of a nested ring, so the convention is worth stating.
pub def rounded_walk (r : Rect) (rad : F64) : List PathCmd :=
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    let start : List PathCmd := single (PathCmd.move_to (point_at (x0 + rad) y0)) in
    let top_edge : List PathCmd := single (PathCmd.line_to (point_at (x1 - rad) y0)) in
    let right_edge : List PathCmd := single (PathCmd.line_to (point_at x1 (y1 - rad))) in
    let bottom_edge : List PathCmd := single (PathCmd.line_to (point_at (x0 + rad) y1)) in
    let left_edge : List PathCmd := single (PathCmd.line_to (point_at x0 (y0 + rad))) in
    let top_right : List PathCmd := arc_cmds (x1 - rad) (y0 + rad) rad 270.0 360.0 in
    let bottom_right : List PathCmd := arc_cmds (x1 - rad) (y1 - rad) rad 0.0 90.0 in
    let bottom_left : List PathCmd := arc_cmds (x0 + rad) (y1 - rad) rad 90.0 180.0 in
    let top_left : List PathCmd := arc_cmds (x0 + rad) (y0 + rad) rad 180.0 270.0 in
    let close : List PathCmd := single PathCmd.close in
    // Clockwise, starting at the top edge's left end: top edge, top-right corner,
    // right edge, bottom-right corner, bottom edge, bottom-left corner, left edge,
    // top-left corner.
    join8 start top_edge top_right right_edge bottom_right bottom_edge
        bottom_left left_edge top_left close

/// A one-command list, so a `PathCmd` literal has a declared type.
pub def single (cmd : PathCmd) : List PathCmd := List.cons cmd List.empty

/// A quarter arc around `(cx, cy)` from `a0` to `a1` degrees, as `line_to`s.
///
/// The angles are in the SCREEN convention (y down, so 0 degrees points right and 90
/// points down), which is why the top-right corner runs 270 to 360 rather than 270
/// down to 180: the walk has to keep going clockwise in device space.
pub def arc_cmds (cx : F64) (cy : F64) (rad : F64) (a0 : F64) (a1 : F64) : List PathCmd :=
    let n : I64 := arc_pieces rad in
    arc_walk cx cy rad a0 a1 n 1i64 List.empty

/// The `line_to`s of an arc, `i` of `n` at a time. Piece 0 is the arc's start point,
/// which the caller has already emitted as the preceding `line_to`, so the walk
/// starts at 1.
#[terminating]
def arc_walk (cx : F64) (cy : F64) (rad : F64) (a0 : F64) (a1 : F64) (n : I64) (i : I64)
    (acc : List PathCmd) : List PathCmd :=
    if I64.gt i n
    then List.reverse acc
    else
        let t : F64 := I64.to_f64 i / I64.to_f64 n in
        let deg : F64 := a0 + (a1 - a0) * t in
        let p : Point := arc_point cx cy rad deg in
        arc_walk cx cy rad a0 a1 n (I64.add i 1i64) (List.cons (PathCmd.line_to p) acc)

/// The point at `deg` on the circle, in device coordinates.
pub def arc_point (cx : F64) (cy : F64) (rad : F64) (deg : F64) : Point :=
    let rads : F64 := deg * 3.141592653589793 / 180.0 in
    point_at (cx + rad * F64.cos rads) (cy + rad * F64.sin rads)

// ═══ Filling through the integrator ═══

/// Fill `cmds` with `col`, walking only the rows and columns `b` names (clipped to
/// the canvas).
pub def fill_path_bounds (c : Canvas) (cmds : List PathCmd) (col : Color)
    (b : Pair (Pair I64 I64) (Pair I64 I64)) : IO Unit :=
    let clipped : Pair (Pair I64 I64) (Pair I64 I64) := clamp_bounds b c in
    fill_path_region c cmds col (bounds_x0 clipped) (bounds_y0 clipped) (bounds_x1 clipped)
        (bounds_y1 clipped)

// ═══ Strokes ═══

/// Stroke `r`'s outline with `width` pixels of `col`, inward.
///
/// Four bands for a square-cornered box. The width is clamped to half the smaller
/// side, so a stroke wider than the shape fills it rather than inverting (which
/// would draw four overlapping bands with a hole in the middle).
pub def stroke_rect (c : Canvas) (r : Rect) (width : F64) (col : Color) : IO Unit :=
    let w : F64 := F64.min width (F64.min (r.width / 2.0) (r.height / 2.0)) in
    if Bool.or (F64.gt 0.0 w) (F64.beq w 0.0)
    then IO.pure Unit.unit
    else
        let top : Rect := box r.x r.y r.width w in
        let bottom : Rect := box r.x (r.y + r.height - w) r.width w in
        let left : Rect := box r.x (r.y + w) w (r.height - 2.0 * w) in
        let right : Rect := box (r.x + r.width - w) (r.y + w) w (r.height - 2.0 * w) in
        do {
            let _ <- fill_rect c top col;
            let _ <- fill_rect c bottom col;
            let _ <- fill_rect c left col;
            fill_rect c right col
        }

/// Stroke a rounded rect: the same four bands, but each corner's band is the
/// OUTER rounded outline minus the inner one, filled through the integrator.
///
/// The four straight bands are inset at their ends by the radius so they do not
/// overlap the corner bands, which would double-blend a translucent stroke and make
/// the corners visibly darker than the edges.
pub def stroke_rounded (c : Canvas) (r : Rect) (radius : F64) (width : F64) (col : Color)
    : IO Unit :=
    let rad : F64 := F64.min radius (F64.min (r.width / 2.0) (r.height / 2.0)) in
    if F64.beq rad 0.0
    then stroke_rect c r width col
    else
        let w : F64 := F64.min width (F64.min (r.width / 2.0) (r.height / 2.0)) in
        if Bool.or (F64.gt 0.0 w) (F64.beq w 0.0)
        then IO.pure Unit.unit
        else
            let top : Rect := box (r.x + rad) r.y (r.width - 2.0 * rad) w in
            let bottom : Rect := box (r.x + rad) (r.y + r.height - w) (r.width - 2.0 * rad) w in
            let left : Rect := box r.x (r.y + rad) w (r.height - 2.0 * rad) in
            let right : Rect := box (r.x + r.width - w) (r.y + rad) w (r.height - 2.0 * rad) in
            // The corners: the full outline in `col`, then the inner rounded rect
            // PUNCHED OUT by drawing the interior with the destination... which a
            // straight-alpha canvas cannot express. Instead the corner band is the
            // outline itself, stroked as a path: two rounded rects, the second one
            // wound the other way so the non-zero rule leaves a band.
            let outer : List PathCmd := rounded_cmds r rad in
            let inner : Rect := box (r.x + w) (r.y + w) (r.width - 2.0 * w) (r.height - 2.0 * w) in
            let innerr : List PathCmd := rounded_reverse_cmds inner (rad - w) in
            let band : List PathCmd := List.append outer innerr in
            do {
                let _ <- fill_rect c top col;
                let _ <- fill_rect c bottom col;
                let _ <- fill_rect c left col;
                let _ <- fill_rect c right col;
                fill_ring_regions c band r rad w col
            }

/// Fill the ring `band` only where it can have ink.
///
/// The ring's bounding box is the whole rect, so `fill_path_bounds` walked every
/// pixel of the widget to decide the band's coverage -- for a card, ~172k pixels
/// whose coverage is almost always zero. A band of width `w` hugs the outline,
/// so four disjoint integer regions cover every pixel the band can reach:
///
///   * the top and bottom bands, FULL WIDTH, for the rows within `rad` of the
///     top and bottom (this is where the arcs live);
///   * the left and right bands for the middle rows, from each edge inward to
///     the arc tangent.
///
/// Splitting on whole rows and columns (rather than floor/ceil-ing each strip
/// separately) is what keeps them from overlapping: a strip and its corner
/// share a boundary, not a pixel, so a partly covered pixel is blended once.
/// Shapes with no straight middle (a pill) or a stroke wider than the corner
/// radius fall back to the full-bounds walk, which is still correct; those are
/// small by construction.
#[terminating]
def fill_ring_regions (c : Canvas) (band : List PathCmd) (r : Rect) (rad : F64) (w : F64)
    (col : Color) : IO Unit :=
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    let ix0 : I64 := F64.to_i64 (F64.floor x0) in
    let iy0 : I64 := F64.to_i64 (F64.floor y0) in
    let ix1 : I64 := F64.to_i64 (F64.ceil x1) in
    let iy1 : I64 := F64.to_i64 (F64.ceil y1) in
    let ax0 : I64 := F64.to_i64 (F64.ceil (x0 + rad)) in
    let ax1 : I64 := F64.to_i64 (F64.floor (x1 - rad)) in
    let ay0 : I64 := F64.to_i64 (F64.ceil (y0 + rad)) in
    let ay1 : I64 := F64.to_i64 (F64.floor (y1 - rad)) in
    if F64.gt w rad
    then fill_path_bounds c band col (bounds_of_rect r)
    else if Bool.or (I64.gt ax0 ax1) (I64.gt ay0 ay1)
    then fill_path_bounds c band col (bounds_of_rect r)
    else do {
        // Row bands first, then the two middle-row side bands. The regions are
        // split on whole pixels and are disjoint, so every partly covered pixel
        // is blended exactly once -- the same bytes the full-bounds walk
        // produced, without its seams of double-blended boundary pixels.
        let _ <- fill_path_region c band col ix0 iy0 ix1 ay0;
        let _ <- fill_path_region c band col ix0 ay1 ix1 iy1;
        let _ <- fill_path_region c band col ix0 ay0 ax0 ay1;
        fill_path_region c band col ax1 ay0 ix1 ay1
    }

/// A rounded rect's outline wound COUNTER-clockwise, so appending it to a clockwise
/// outline makes a ring under the non-zero rule.
pub def rounded_reverse_cmds (r : Rect) (radius : F64) : List PathCmd :=
    List.reverse (rounded_cmds r radius)

/// A `Rect` from four numbers. Named `box` rather than `rect_at` because `canopy`
/// already exports a `rect_at` (an index into a rect list), and a mote that imports
/// it would otherwise bind that one -- which is exactly what happened here, and
/// reported as a baffling `expected I64, found F64`.
pub def box (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r
