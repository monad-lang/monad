#![mote { name := "canopy_gl_frame", deps := [canopy, canopy_layout, canopy_gl, web_wasm] }]

use canopy {Color, Primitive, Rect}
use canopy_gl {
    GlRenderer, GlRenderer.clear, GlRenderer.create, GlRenderer.draw, GlRenderer.size,
    MaybeRenderer.item, Stats, Stats.draws, Stats.triangles,
}
use web_wasm::dom {Dom.append, Dom.create, Dom.set_attr, Dom.root}
use web_wasm::types {Node}

/// A rect.
def rect (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

/// The frame's display list: every `Primitive` kind the flattener handles.
///
/// A `translate` and a `push_clip` are in it because those are the two the flattener
/// RESOLVES rather than passes through, which is where a bug hides.
def frame_prims (u : Unit) : List Primitive :=
    let body : List Primitive := [
        Primitive.fill_rect (rect 16.0 16.0 200.0 80.0) 8.0 (Color.rgb 240i64 240i64 245i64),
        Primitive.fill_rect (rect 24.0 24.0 60.0 24.0) 6.0 (Color.rgb 60i64 100i64 220i64),
        Primitive.stroke_rect (rect 24.0 60.0 120.0 28.0) 0.0 1.0 (Color.rgb 200i64 200i64 210i64),
        Primitive.translate 0.0 100.0 [
            Primitive.fill_rect (rect 16.0 16.0 40.0 20.0) 0.0 (Color.rgb 220i64 60i64 60i64),
        ],
        Primitive.push_clip (rect 0.0 0.0 160.0 160.0),
        Primitive.fill_rect (rect 140.0 20.0 80.0 60.0) 2.0 (Color.rgb 100i64 200i64 120i64),
        Primitive.pop_clip,
    ] in
    body

/// Draw one frame. `-1` when the context is unavailable, `0` when it drew.
///
/// A scalar rather than a struct because a wasm export returns a scalar. What a frame
/// COST is not reported here: `Stats` and `Mesh` miscompile on `wasm32-unknown-unknown`
/// today (a field read whose record type arrived through an `IO` result answers garbage
/// -- the same family as the `Ref.get` defect `canopy_web`'s gate documents), so the
/// harness counts the GL CALLS instead. Those are side effects the stub observes
/// directly, and they are the stronger evidence anyway: the numbers a renderer reports
/// about itself are exactly the ones a buggy renderer gets wrong.
#[export "c"]
def canopy_gl_frame (dummy : I64) : IO I64 := do {
    let _ : I64 := dummy;
    let node <- make_canvas unit;
    let made <- GlRenderer.create node;
    let maybe : Option GlRenderer := MaybeRenderer.item made;
    match maybe {
        Option.none => IO.pure (-1i64),
        Option.some r => draw_it r,
    }
}

/// Clear, draw, and answer `0`.
def draw_it (r : GlRenderer) : IO I64 := do {
    let _ <- GlRenderer.clear r (Color.rgb 250i64 250i64 252i64);
    let _ <- GlRenderer.draw r (frame_prims unit);
    IO.pure 0i64
}

/// A `<canvas>`, sized in both the buffer attributes and a CSS box.
def make_canvas (u : Unit) : IO Node := do {
    let node <- Dom.create "canvas";
    Dom.set_attr node "id" "canopy-gl";
    Dom.set_attr node "width" "320";
    Dom.set_attr node "height" "200";
    Dom.set_attr node "style" "display:block;width:320px;height:200px";
    let root <- Dom.root;
    let _ <- Dom.append root node;
    IO.pure node
}

def main : IO Unit := IO.pure unit
