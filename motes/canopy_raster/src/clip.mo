/// The clip stack: a rect, intersected with its parent.
///
/// `canopy`'s `Primitive` has `push_clip`/`pop_clip`, and the plan's Phase 4 says
/// the clip stack is a rect list. Why a rect and not an arbitrary path: a
/// scrollable viewport, a rounded card and a masked image all clip to a rectangle
/// (a rounded one clips to its rounded outline, which v1 does not implement -- see
/// the note below), and a rect clip is what lets `fill_rect`'s fast path stay a
/// direct write.
///
/// ## Intersection, not replacement
///
/// A nested `push_clip` INTERSECTS with the enclosing one. That is the whole point
/// of a stack: a list of rects where the last one wins would let a scroll viewport
/// inside a card paint outside the card. `Clip.intersect` is therefore what `push`
/// calls, and a push whose rect does not overlap its parent produces an EMPTY rect
/// -- every subsequent draw is a no-op, which is the correct rendering of "this
/// region is entirely outside its container".
///
/// ## The empty rect
///
/// An empty clip is `width <= 0` or `height <= 0`. `Clip.covers` answers `false`
/// for every pixel then, and every drawing entry point checks it before doing any
/// work -- so a pushed-out clip costs one comparison per primitive rather than a
/// full coverage pass that discards everything.
use canopy_layout {Rect}
use lib::buffer {Canvas, clamp_i64}
use lib::shapes {box}

/// A clip region: one rect, plus whether anything is visible at all.
pub struct Clip {
    area : Rect,
    empty : Bool,
}

/// The whole canvas: the clip a frame starts with.
pub def Clip.full (c : Canvas) : Clip :=
    let r : Rect := box 0.0 0.0 (I64.to_f64 (Canvas.width c)) (I64.to_f64 (Canvas.height c)) in
    let k : Clip := { area := r, empty := false } in k

/// A clip that draws nothing.
pub def Clip.none : Clip :=
    let r : Rect := box 0.0 0.0 0.0 0.0 in
    let k : Clip := { area := r, empty := true } in k

/// The clip's rectangle, for a caller that wants to bound a damage rect by it.
pub def Clip.area (k : Clip) : Rect := k.area

/// Whether the clip admits any pixel at all.
pub def Clip.is_empty (k : Clip) : Bool := k.empty

/// `push r` onto `k`: the intersection of the two.
pub def Clip.push (k : Clip) (r : Rect) : Clip :=
    if k.empty
    then Clip.none
    else
        let a : Rect := k.area in
        let x0 : F64 := F64.max a.x r.x in
        let y0 : F64 := F64.max a.y r.y in
        let x1 : F64 := F64.min (a.x + a.width) (r.x + r.width) in
        let y1 : F64 := F64.min (a.y + a.height) (r.y + r.height) in
        let w : F64 := x1 - x0 in
        let h : F64 := y1 - y0 in
        if Bool.or (F64.gt 0.0 w) (F64.gt 0.0 h)
        then Clip.none
        else if Bool.or (F64.beq w 0.0) (F64.beq h 0.0)
        then Clip.none
        else
            let out : Clip := { area := box x0 y0 w h, empty := false } in
            out

/// Whether the clip admits pixel `(x, y)`. A pixel is admitted when its CENTRE is
/// inside: a clip at `x = 10.5` admits pixel 10's second half, which is what a
/// fractional scroll offset should do. Testing the integer coordinate instead would
/// make a half-pixel scroll jump a whole pixel.
pub def Clip.covers (k : Clip) (x : I64) (y : I64) : Bool :=
    if k.empty
    then false
    else
        let a : Rect := k.area in
        let cx : F64 := I64.to_f64 x + 0.5 in
        let cy : F64 := I64.to_f64 y + 0.5 in
        Bool.and (F64.gt cx (a.x - 0.5))
            (Bool.and (F64.gt (a.x + a.width) (cx - 0.5))
                (Bool.and (F64.gt cy (a.y - 0.5)) (F64.gt (a.y + a.height) (cy - 0.5))))

/// The clip's rows, as `(y0, y1)` whole pixels, clamped to the canvas. A drawing
/// function uses this instead of the shape's own bounds so a shape reaching past the
/// clip is walked only where it can be seen.
pub def Clip.rows (k : Clip) (c : Canvas) : Pair I64 I64 :=
    if k.empty
    then Pair.pair 0i64 0i64
    else
        let a : Rect := k.area in
        let y0 : I64 := clamp_i64 (F64.to_i64 (F64.floor a.y)) 0i64 (Canvas.height c) in
        let y1 : I64 := clamp_i64 (F64.to_i64 (F64.ceil (a.y + a.height))) 0i64 (Canvas.height c) in
        Pair.pair y0 y1

/// The clip's columns, as `(x0, x1)` whole pixels, clamped to the canvas.
pub def Clip.cols (k : Clip) (c : Canvas) : Pair I64 I64 :=
    if k.empty
    then Pair.pair 0i64 0i64
    else
        let a : Rect := k.area in
        let x0 : I64 := clamp_i64 (F64.to_i64 (F64.floor a.x)) 0i64 (Canvas.width c) in
        let x1 : I64 := clamp_i64 (F64.to_i64 (F64.ceil (a.x + a.width))) 0i64 (Canvas.width c) in
        Pair.pair x0 x1
