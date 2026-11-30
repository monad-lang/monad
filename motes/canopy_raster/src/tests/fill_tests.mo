// The fill fast paths, checked against the rule they replace.
//
// A whole-pixel fill is a row copy and a rounded fill is an integer interior plus
// a coverage rim; both exist only because walking every pixel through the
// coverage integrator measured at seconds per frame. The contract is that they
// write EXACTLY the bytes the walk would, so these tests render the same shape
// both ways and compare every pixel. A seam from floor/ceil-ing two regions onto
// the same pixel, or an interior pixel whose coverage is not quite 1, shows up
// as a failing pixel rather than as a slightly darker edge nobody notices.
use canopy_layout {Rect}
use canopy_paint {Color, ColorBytes, PathCmd}
use lib::buffer {Canvas, Canvas.new, Canvas.pixel, Canvas.width, Canvas.height, Canvas.fill_pixels}
use lib::shapes {
    fill_rounded_rect, fill_path_bounds, rounded_cmds, rounded_reverse_cmds, stroke_rounded,
    fill_rect, box,
}
use lib::coverage {bounds_of_rect}

// ═══ Helpers ═══

def rect_of (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

def same_px (a : ColorBytes) (b : ColorBytes) : Bool :=
    I64.beq (U8.to_i64 a.r) (U8.to_i64 b.r)
        && I64.beq (U8.to_i64 a.g) (U8.to_i64 b.g)
        && I64.beq (U8.to_i64 a.b) (U8.to_i64 b.b)
        && I64.beq (U8.to_i64 a.a) (U8.to_i64 b.a)

#[terminating]
def same_cols (a : Canvas) (b : Canvas) (x : I64) (y : I64) (w : I64) : Bool :=
    if I64.lt (I64.sub w 1i64) x
    then true
    else same_px (Canvas.pixel a x y) (Canvas.pixel b x y) && same_cols a b (I64.add x 1i64) y w

#[terminating]
def same_rows (a : Canvas) (b : Canvas) (y : I64) (h : I64) : Bool :=
    if I64.lt (I64.sub h 1i64) y
    then true
    else same_cols a b 0i64 y (Canvas.width a) && same_rows a b (I64.add y 1i64) h

def same_canvas (a : Canvas) (b : Canvas) : Bool := same_rows a b 0i64 (Canvas.height a)

def is_col (c : Canvas) (x : I64) (y : I64) (col : Color) : Bool :=
    same_px (Canvas.pixel c x y) (Color.to_bytes col)

#[test]
def test_fill_pixels_covers_only_the_region : IO Bool := do {
    let c <- Canvas.new 8i64 8i64;
    Canvas.fill_pixels c 2i64 3i64 6i64 5i64 (Color.to_bytes (Color.rgb 200i64 10i64 10i64));
    IO.pure (is_col c 2i64 3i64 (Color.rgb 200i64 10i64 10i64)
        && is_col c 5i64 4i64 (Color.rgb 200i64 10i64 10i64)
        && is_col c 1i64 3i64 (Color.transparent)
        && is_col c 6i64 5i64 (Color.transparent)
        && is_col c 2i64 2i64 (Color.transparent)
        && is_col c 2i64 5i64 (Color.transparent))
}

#[test]
def test_fill_pixels_clips_to_the_surface : IO Bool := do {
    let c <- Canvas.new 4i64 4i64;
    Canvas.fill_pixels c 2i64 3i64 10i64 10i64 (Color.to_bytes (Color.rgb 1i64 2i64 3i64));
    // Only the part the surface has room for lands; the copy clamps the rest.
    IO.pure (is_col c 2i64 3i64 (Color.rgb 1i64 2i64 3i64)
        && is_col c 3i64 3i64 (Color.rgb 1i64 2i64 3i64)
        && is_col c 0i64 3i64 (Color.transparent)
        && is_col c 2i64 2i64 (Color.transparent))
}

/// The fractional rounded rect -- the card shape that dominated the widget
/// frame -- must be byte-identical to the coverage walk it replaces.
#[test]
def test_rounded_fill_matches_coverage_walk : IO Bool := do {
    let r : Rect := rect_of 3.3 4.7 57.4 30.2;
    let area : Rect := rect_of 0.0 0.0 64.0 40.0;
    let col : Color := Color.rgb 40i64 90i64 220i64;
    let a <- Canvas.new 64i64 40i64;
    let b <- Canvas.new 64i64 40i64;
    fill_path_bounds a (rounded_cmds r 6.0) col (bounds_of_rect r);
    fill_rounded_rect b r 6.0 col area;
    IO.pure (same_canvas a b)
}

/// A translucent fill must COMPOSITE, not overwrite: the fast path is gated on
/// opacity for exactly this case.
#[test]
def test_translucent_rounded_fill_composites : IO Bool := do {
    let r : Rect := rect_of 3.3 4.7 57.4 30.2;
    let area : Rect := rect_of 0.0 0.0 64.0 40.0;
    let col : Color := Color.with_alpha (Color.rgb 40i64 90i64 220i64) 0.4;
    let a <- Canvas.new 64i64 40i64;
    let b <- Canvas.new 64i64 40i64;
    Canvas.clear a (Color.rgb 250i64 250i64 252i64);
    Canvas.clear b (Color.rgb 250i64 250i64 252i64);
    fill_path_bounds a (rounded_cmds r 6.0) col (bounds_of_rect r);
    fill_rounded_rect b r 6.0 col area;
    IO.pure (same_canvas a b)
}

/// The reference stroke the region partition replaces: four straight bands plus
/// the whole ring through the full-bounds walk.
def full_stroke (c : Canvas) (r : Rect) (radius : F64) (width : F64) (col : Color) : IO Unit := do {
    let rad : F64 := F64.min radius (F64.min (r.width / 2.0) (r.height / 2.0));
    let w : F64 := F64.min width (F64.min (r.width / 2.0) (r.height / 2.0));
    let top : Rect := box (r.x + rad) r.y (r.width - 2.0 * rad) w;
    let bottom : Rect := box (r.x + rad) (r.y + r.height - w) (r.width - 2.0 * rad) w;
    let left : Rect := box r.x (r.y + rad) w (r.height - 2.0 * rad);
    let right : Rect := box (r.x + r.width - w) (r.y + rad) w (r.height - 2.0 * rad);
    let outer : List PathCmd := rounded_cmds r rad;
    let inner : Rect := box (r.x + w) (r.y + w) (r.width - 2.0 * w) (r.height - 2.0 * w);
    let innerr : List PathCmd := rounded_reverse_cmds inner (rad - w);
    let band : List PathCmd := List.append outer innerr;
    let _ <- fill_rect c top col;
    let _ <- fill_rect c bottom col;
    let _ <- fill_rect c left col;
    let _ <- fill_rect c right col;
    fill_path_bounds c band col (bounds_of_rect r)
}

#[test]
def test_stroke_ring_matches_full_walk : IO Bool := do {
    let r : Rect := rect_of 4.4 5.6 55.2 28.4;
    let col : Color := Color.rgb 180i64 40i64 40i64;
    let a <- Canvas.new 64i64 40i64;
    let b <- Canvas.new 64i64 40i64;
    full_stroke a r 6.0 2.0 col;
    stroke_rounded b r 6.0 2.0 col;
    IO.pure (same_canvas a b)
}
