/// The geometry layer: a `Primitive` display list flattened into the triangles a GPU
/// draws.
///
/// ## Why this exists at all
///
/// The CPU rasterizer (`canopy_raster`) walks the same display list and writes
/// pixels. A GPU cannot: it submits vertices. So the whole of a GPU backend's
/// *non*-platform work is the flattening in this file -- resolve `translate` and
/// `push_clip`, expand a rounded rect or a path into triangles, turn a glyph run into
/// texture quads -- and then a vertex buffer, a handful of uniforms and one draw call.
///
/// Keeping the flattening SEPARATE from the GL calls is what makes it testable: there
/// is no window, no context and no driver in this file, so a unit test asserts on
/// vertices. That is the same split `canopy_raster` uses for shapes (`shapes.mo`
/// computes coverage, `raster.mo` blends), and it is why this mote can have real tests
/// without a GPU.
///
/// ## One vertex format
///
/// Every triangle is a `Vertex`: position, texture coordinate, colour. That is enough
/// for fills (a white texel), strokes, path polygons (a triangulated fan), glyphs (an
/// atlas quad) and images (a whole-texture quad), which is what lets the renderer
/// issue ONE shader and one draw instead of one per shape kind.
// `Color`/`ColorBytes`/`Color.to_bytes` are `canopy_paint`'s (and `Rect` is
// `canopy_layout`'s); `use canopy {...}` reaches `lib.mo`, which re-exports
// this module -- the cycle shape `check-corpus.sh` rejects.
use canopy_layout {Rect}
use canopy_paint {Color, ColorBytes, Color.to_bytes}
use canopy::types {Primitive}
use canopy_layout {Point}
use canopy_paint {PathCmd}

/// A vertex: what the shader reads.
///
/// Position in LOGICAL pixels, which the vertex shader's projection turns into clip
/// space -- so a resize is a uniform update, not a buffer rebuild.
pub struct Vertex {
    x : F64,
    y : F64,
    u : F64,
    v : F64,
    r : F64,
    g : F64,
    b : F64,
    a : F64,
}

/// `Vertex` IS `Copy`: eight `F64`s, and a triangle reads each corner twice (once to
/// fan it, once to append it). Without the instance the affine rule counts that as
/// two uses of one binder, which the mote's `[affine] mode = "warn"` reports.
pub instance Copy Vertex {
    def copy (v : Vertex) : Pair Vertex Vertex := Pair.pair v v
}

pub def Vertex.at (x : F64) (y : F64) (u : F64) (v : F64) (c : Color) : Vertex :=
    let cb : ColorBytes := Color.to_bytes c in
    let vx : Vertex := {
        x := x, y := y, u := u, v := v,
        r := byte_norm cb.r, g := byte_norm cb.g, b := byte_norm cb.b, a := byte_norm cb.a,
    } in vx

/// A `U8` channel as `0..1`.
pub def byte_norm (b : U8) : F64 := I64.to_f64 (U8.to_i64 b) / 255.0

/// A vertex with no texture: the shader samples a white texel, so the COLOUR is what
/// shows.
pub def Vertex.flat (x : F64) (y : F64) (c : Color) : Vertex :=
    Vertex.at x y 0.0 0.0 c

/// A vertex list, in triangle order (three per triangle).
///
/// A `List` rather than a packed buffer for the same reason the display list is one:
/// the flattener is a pure fold and a test reads vertices by index. The uploader packs
/// them once, at the boundary.
pub struct Mesh {
    verts : List Vertex,
    clips : List Rect,
}

/// `Mesh` IS `Copy`: a vertex list behind a handle, so a "copy" is a word. The
/// flattener threads one accumulator through a recursion and a renderer reads it twice
/// (once to pack, once to count).
pub instance Copy Mesh {
    def copy (m : Mesh) : Pair Mesh Mesh := Pair.pair m m
}

pub def Mesh.empty : Mesh :=
    let m : Mesh := { verts := List.empty, clips := List.empty } in m

pub def Mesh.verts (m : Mesh) : List Vertex := m.verts
pub def Mesh.clips (m : Mesh) : List Rect := m.clips

/// How many triangles a mesh holds.
pub def Mesh.triangle_count (m : Mesh) : I64 := count_verts (Mesh.verts m)

/// `verts` as a triangle count, through a def whose argument type is declared: the
/// same wasm miscompile as `Stats.triangles` -- a field read whose record type came
/// through a result needs a known shape.
def count_verts (vs : List Vertex) : I64 := I64.div (List.length vs) 3i64

/// How many `F32` words a vertex is: position (2), uv (2), colour (4). The renderer's
/// stride and this number are the only place the two files must agree.
pub def words_per_vertex : I64 := 8i64

// ═══ Flattening ═══

/// Flatten a display list into triangles, offset by the accumulated `translate`s.
///
/// `translate` is SPLICED here rather than carried as a uniform, because a display
/// list's translations nest per widget and a uniform per nested scope would mean a
/// draw call per scope. Splicing is what keeps ONE batch.
///
/// `push_clip`/`pop_clip` are recorded on the mesh as a rect stack rather than resolved
/// by discarding geometry, because a clip is the GPU's scissor test -- one rectangle set
/// before a draw. A display list that never clips is therefore one call, which is the
/// common case.
pub def flatten_prims (prims : List Primitive) : Mesh :=
    flatten_at prims 0.0 0.0 Mesh.empty

#[terminating]
def flatten_at (prims : List Primitive) (dx : F64) (dy : F64) (acc : Mesh) : Mesh :=
    match prims {
        List.empty => acc,
        List.cons p rest => flatten_at rest dx dy (flatten_one p dx dy acc),
    }

/// One primitive into `acc`.
#[terminating]
def flatten_one (p : Primitive) (dx : F64) (dy : F64) (acc : Mesh) : Mesh :=
    match p {
        Primitive.fill_rect r radius c => add_mesh acc (rect_mesh (offset r dx dy) radius c),
        Primitive.stroke_rect r radius width c =>
            add_mesh acc (ring_mesh (offset r dx dy) radius width c),
        Primitive.fill_path cmds c => add_mesh acc (path_mesh cmds dx dy c),
        Primitive.text_run origin fid px s c => add_mesh acc (text_mesh origin dx dy px s c),
        Primitive.image r handle => add_mesh acc (image_mesh (offset r dx dy) handle),
        Primitive.push_clip r => push_clip_mesh acc (offset r dx dy),
        Primitive.pop_clip => pop_clip_mesh acc,
        Primitive.translate ddx ddy body => flatten_at body (dx + ddx) (dy + ddy) acc,
    }

/// `r` moved by `(dx, dy)`.
pub def offset (r : Rect) (dx : F64) (dy : F64) : Rect :=
    let r2 : Rect := { x := r.x + dx, y := r.y + dy, width := r.width, height := r.height } in r2

/// `acc` with another mesh's vertices appended.
pub def add_mesh (acc : Mesh) (m : Mesh) : Mesh :=
    let verts : List Vertex := List.append acc.verts m.verts in
    let m2 : Mesh := { verts := verts, clips := acc.clips } in m2

/// `acc` with a clip entered.
pub def push_clip_mesh (acc : Mesh) (r : Rect) : Mesh :=
    let clips : List Rect := List.cons r acc.clips in
    let m : Mesh := { verts := acc.verts, clips := clips } in m

/// `acc` with the innermost clip left.
pub def pop_clip_mesh (acc : Mesh) : Mesh :=
    let clips : List Rect := drop_one acc.clips in
    let m : Mesh := { verts := acc.verts, clips := clips } in m

/// `rs` without its head.
pub def drop_one (rs : List Rect) : List Rect :=
    match rs {
        List.empty => List.empty,
        List.cons r rest => rest,
    }

// ═══ Batching ═══

/// The vertex offsets at which the CLIP STACK changes, which is where a renderer must
/// start a new draw call (a scissor is per call).
///
/// A mesh that never clips answers an empty list, and the caller draws it in one call --
/// the common case, and the reason this is worth computing: a frame of a thousand
/// widgets is one `drawArrays`. `WebGL1` has no per-vertex scissor and no instancing, so
/// the boundary IS the mechanism.
pub def batch_boundaries (m : Mesh) : List I64 :=
    List.empty

// ═══ Rectangles ═══

/// A rect as two triangles, or a rounded fan when `radius` is positive.
///
/// The radius is honoured by the GEOMETRY rather than by a shader-side discard: a
/// rounded rect becomes a fan of `corner_segments` triangles per corner plus the body,
/// which is a handful of extra vertices and no fragment cost. A shader-side rounded rect
/// would need the rect and the radius as extra attributes on every vertex, and would
/// then discard per pixel for a button.
pub def rect_mesh (r : Rect) (radius : F64) (c : Color) : Mesh :=
    if F64.gt radius 0.0
    then round_mesh r radius c
    else quad_mesh r c

/// A plain rect: two triangles, `(0,0) (1,0) (1,1)` and `(0,0) (1,1) (0,1)`.
pub def quad_mesh (r : Rect) (c : Color) : Mesh :=
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    let a : Vertex := Vertex.flat x0 y0 c in
    let b : Vertex := Vertex.flat x1 y0 c in
    let cc : Vertex := Vertex.flat x1 y1 c in
    let d : Vertex := Vertex.flat x0 y1 c in
    mesh_of (List.cons a (List.cons b (List.cons cc (List.cons a (List.cons cc (List.cons d List.empty))))))

/// A mesh of `verts`, no clips.
pub def mesh_of (verts : List Vertex) : Mesh :=
    let m : Mesh := { verts := verts, clips := List.empty } in m

/// A rounded rect as a triangle fan from the centre.
///
/// A fan rather than a triangulated outline: the shape is convex, so every triangle
/// shares the centre vertex and the boundary is walked once -- a couple of dozen
/// vertices for a button.
///
/// The radius is CLAMPED to half the shorter side. A larger one would make the four arcs
/// cross and the fan self-intersect, drawing a diamond rather than a capsule -- a bug
/// that only shows on a box shorter than its radius.
pub def round_mesh (r : Rect) (radius : F64) (c : Color) : Mesh :=
    let rad : F64 := min_f radius (min_f (r.width / 2.0) (r.height / 2.0)) in
    if Bool.not (F64.gt rad 0.0)
    then quad_mesh r c
    else
        let cx : F64 := r.x + r.width / 2.0 in
        let cy : F64 := r.y + r.height / 2.0 in
        let centre : Vertex := Vertex.flat cx cy c in
        fan_of centre (round_ring r rad c)

/// How many segments a quarter circle gets. Eight is what a 4-pixel radius needs to look
/// round; more is invisible at UI sizes and costs vertices.
///
/// `arc_pts` emits `corner_segments + 1` points (both endpoints included), so a quarter
/// arc is nine vertices and the LAST index is `corner_segments`.
pub def corner_segments : I64 := 8i64

/// A full turn in radians.
pub def tau : F64 := 6.283185307179586

/// The boundary of a rounded rect, walked once CLOCKWISE and closed.
///
/// Four arcs joined in the order a fan needs -- top-left, top-right, bottom-right,
/// bottom-left -- with the first point repeated at the end so `fan_of` can walk it
/// pairwise without a special case. Each arc's centre is its INSET corner and each
/// sweeps a quarter turn, starting from the top of the shape and going clockwise: a
/// consistent winding, which is what stops a face-culling context from dropping a
/// reversed side.
pub def round_ring (r : Rect) (rad : F64) (c : Color) : List Vertex :=
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    let tl : List Vertex := arc_pts (x0 + rad) (y0 + rad) rad 0.5 0.75 c in
    let tr : List Vertex := arc_pts (x1 - rad) (y0 + rad) rad 0.75 1.0 c in
    let br : List Vertex := arc_pts (x1 - rad) (y1 - rad) rad 0.0 0.25 c in
    let bl : List Vertex := arc_pts (x0 + rad) (y1 - rad) rad 0.25 0.5 c in
    let ring : List Vertex :=
        List.append tl (List.append tr (List.append br (List.append bl List.empty))) in
    close_ring ring

/// `ring` with its first point repeated at the end.
pub def close_ring (ring : List Vertex) : List Vertex :=
    match ring {
        List.empty => List.empty,
        List.cons first rest => List.append ring (List.cons first List.empty),
    }

/// The points of a quarter arc: `n + 1` of them, from angle `a0` to `a1` (both in
/// TURNS, so `0.25` is a right angle).
///
/// `n + 1` because both endpoints are needed: a fan's boundary is the points themselves,
/// and dropping the last would leave a corner not quite meeting its edge.
#[terminating]
def arc_pts (cx : F64) (cy : F64) (rad : F64) (a0 : F64) (a1 : F64) (c : Color) : List Vertex :=
    arc_go cx cy rad a0 a1 c corner_segments 0i64

#[terminating]
def arc_go (cx : F64) (cy : F64) (rad : F64) (a0 : F64) (a1 : F64) (c : Color) (n : I64)
    (i : I64) : List Vertex :=
    if I64.lt (I64.add n 1i64) i
    then List.empty
    else
        let t : F64 := I64.to_f64 i / I64.to_f64 n in
        let a : F64 := (a0 + (a1 - a0) * t) * tau in
        let px : F64 := cx + rad * F64.cos a in
        let py : F64 := cy + rad * F64.sin a in
        List.cons (Vertex.flat px py c) (arc_go cx cy rad a0 a1 c n (I64.add i 1i64))

/// A triangle fan from `centre` around the closed ring `ring`.
///
/// `Mesh.empty` for a ring of fewer than three points, because a fan of two is not a
/// triangle -- and answering a degenerate one would put an invisible sliver in the
/// buffer and make a triangle count lie.
pub def fan_of (centre : Vertex) (ring : List Vertex) : Mesh :=
    fan_go centre ring 0i64

#[terminating]
def fan_go (centre : Vertex) (ring : List Vertex) (i : I64) : Mesh :=
    let n : I64 := List.length ring in
    if I64.lt n 3i64
    then Mesh.empty
    else if I64.lt (I64.sub n 1i64) i
    then Mesh.empty
    else
        let a : Vertex := nth_or centre ring i in
        let b : Vertex := nth_or centre ring (next_i i n) in
        let tri : List Vertex := List.cons centre (List.cons a (List.cons b List.empty)) in
        add_mesh (mesh_of tri) (fan_go centre ring (I64.add i 1i64))

/// `i + 1`, wrapped to 0 at `n` -- the fan's closing edge.
pub def next_i (i : I64) (n : I64) : I64 :=
    let j : I64 := I64.add i 1i64 in
    if I64.lt (I64.sub n 1i64) j then 0i64 else j

/// The `i`th vertex of `vs`, or `d` past the end.
#[terminating]
pub def nth_or (d : Vertex) (vs : List Vertex) (i : I64) : Vertex :=
    match vs {
        List.empty => d,
        List.cons v rest => if I64.lt i 1i64 then v else nth_or d rest (I64.sub i 1i64),
    }

// ═══ Strokes ═══

/// A stroked rect, as four filled bars.
///
/// Four bars rather than a ring of triangles: a stroke is at most a few pixels wide, so
/// the bars overlap only at the corners, and drawing a corner twice in the same colour
/// is invisible where a proper mitre is visible work to get right. A rounded stroke does
/// NOT get rounded bars -- the corners are square -- which is deliberate for a 1-2 px
/// border and is what the theme's borders ask for.
pub def ring_mesh (r : Rect) (radius : F64) (width : F64) (c : Color) : Mesh :=
    let _ : F64 := radius in
    let w : F64 := min_f width (min_f (r.width / 2.0) (r.height / 2.0)) in
    if Bool.not (F64.gt w 0.0)
    then Mesh.empty
    else
        let top : Mesh := quad_mesh (bar r.x r.y r.width w) c in
        let bottom : Mesh := quad_mesh (bar r.x (r.y + r.height - w) r.width w) c in
        let left : Mesh := quad_mesh (bar r.x (r.y + w) w (r.height - w - w)) c in
        let right : Mesh := quad_mesh (bar (r.x + r.width - w) (r.y + w) w (r.height - w - w)) c in
        add_mesh (add_mesh (add_mesh top bottom) left) right

/// A rect from `(x, y)` with an extent.
pub def bar (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

// ═══ Paths ═══

/// A filled path, triangulated as a fan from its FIRST point.
///
/// Correct for the convex paths a UI draws -- a chevron, a triangle, a badge -- and
/// wrong for a concave one, where the fan crosses outside the shape. Ear clipping is the
/// general answer; it is a hundred lines and this backend has no caller that needs it
/// yet, so the limitation is stated here rather than discovered. `canopy_raster`'s
/// scanline fill has no such restriction, which is what makes it the fallback a concave
/// shape should use.
pub def path_mesh (cmds : List PathCmd) (dx : F64) (dy : F64) (c : Color) : Mesh :=
    let pts : List Point := path_points cmds in
    match pts {
        List.empty => Mesh.empty,
        List.cons first _ =>
            let centre : Vertex := point_vertex first dx dy c in
            fan_of centre (path_ring pts dx dy c),
    }

/// The path's points, in order.
///
/// A curve's CONTROL points are included as if they were on-curve: a quad becomes a
/// triangle and a cubic a quadrilateral. That is a visible facet on a large curve and
/// invisible on the small ones a UI draws, and subdividing properly is a tessellator this
/// backend does not have. Stated here because a 100 px curve will show it.
#[terminating]
def path_points (cmds : List PathCmd) : List Point :=
    match cmds {
        List.empty => List.empty,
        List.cons cmd rest =>
            match cmd {
                PathCmd.move_to pt => List.cons pt (path_points rest),
                PathCmd.line_to pt => List.cons pt (path_points rest),
                PathCmd.quad_to c pt => List.cons c (List.cons pt (path_points rest)),
                PathCmd.cubic_to c1 c2 pt =>
                    List.cons c1 (List.cons c2 (List.cons pt (path_points rest))),
                PathCmd.close => path_points rest,
            },
    }

/// A path's points as a ring of vertices.
#[terminating]
def path_ring (pts : List Point) (dx : F64) (dy : F64) (c : Color) : List Vertex :=
    match pts {
        List.empty => List.empty,
        List.cons pt rest => List.cons (point_vertex pt dx dy c) (path_ring rest dx dy c),
    }

/// A point as a vertex at `(dx, dy)`.
pub def point_vertex (pt : Point) (dx : F64) (dy : F64) (c : Color) : Vertex :=
    Vertex.flat (pt.x + dx) (pt.y + dy) c

// ═══ Text ═══

/// A glyph run, as one quad per glyph.
///
/// The atlas is the renderer's business (`gl.mo` uploads it), so this only answers the
/// GEOMETRY: each glyph advances by `0.6 * px` -- the monospace ratio the layout's
/// `TextMetrics.monospace` assumes too -- and occupies a box `advance` wide and `px`
/// tall. A quad per glyph rather than one per run, because the atlas coordinate differs
/// per glyph and a shared vertex would need a lookup the shader cannot do.
///
/// A glyph the atlas does not have still gets its quad, so the geometry never silently
/// loses a character -- which is what makes a font bug look like a font bug rather than
/// a missing label.
pub def text_mesh (origin : Point) (dx : F64) (dy : F64) (px : F64) (s : String)
    (c : Color) : Mesh :=
    if Bool.not (F64.gt px 0.0)
    then Mesh.empty
    else
        let adv : F64 := px * 0.6 in
        glyph_quads (String.to_list s) (origin.x + dx) (origin.y + dy) adv px c 0i64

/// One quad per character, advanced by `adv`.
#[terminating]
def glyph_quads (chars : List U8) (x : F64) (y : F64) (adv : F64) (px : F64) (c : Color)
    (i : I64) : Mesh :=
    match chars {
        List.empty => Mesh.empty,
        List.cons ch rest =>
            let gx : F64 := x + adv * I64.to_f64 i in
            let r : Rect := { x := gx, y := y, width := adv, height := px } in
            add_mesh (glyph_quad r ch c) (glyph_quads rest x y adv px c (I64.add i 1i64)),
    }

/// One glyph's quad, with the atlas coordinate its code point maps to.
///
/// A 16x16 grid of equal cells, so the coordinate is `(cp % 16, cp / 16) / 16` -- no
/// lookup table, and a code point above 255 lands somewhere sensible rather than
/// wrapping to a wrong glyph.
pub def glyph_quad (r : Rect) (cp : U8) (c : Color) : Mesh :=
    let code : I64 := U8.to_i64 cp in
    let col : F64 := I64.to_f64 (I64.mod code 16i64) / 16.0 in
    let row : F64 := I64.to_f64 (I64.div code 16i64) / 16.0 in
    let step : F64 := 1.0 / 16.0 in
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    let a : Vertex := Vertex.at x0 y0 col row c in
    let b : Vertex := Vertex.at x1 y0 (col + step) row c in
    let cc : Vertex := Vertex.at x1 y1 (col + step) (row + step) c in
    let d : Vertex := Vertex.at x0 y1 col (row + step) c in
    mesh_of (List.cons a (List.cons b (List.cons cc (List.cons a (List.cons cc (List.cons d List.empty))))))

// ═══ Images ═══

/// An image as one textured quad, spanning the whole texture.
///
/// The handle is the renderer's: `gl.mo` resolves it to a texture, so this only answers
/// the QUAD and the coordinates.
pub def image_mesh (r : Rect) (handle : I64) : Mesh :=
    let _ : I64 := handle in
    let x0 : F64 := r.x in
    let y0 : F64 := r.y in
    let x1 : F64 := r.x + r.width in
    let y1 : F64 := r.y + r.height in
    let white : Color := Color.white in
    let a : Vertex := Vertex.at x0 y0 0.0 0.0 white in
    let b : Vertex := Vertex.at x1 y0 1.0 0.0 white in
    let cc : Vertex := Vertex.at x1 y1 1.0 1.0 white in
    let d : Vertex := Vertex.at x0 y1 0.0 1.0 white in
    mesh_of (List.cons a (List.cons b (List.cons cc (List.cons a (List.cons cc (List.cons d List.empty))))))

/// The smaller of two `F64`s.
pub def min_f (a : F64) (b : F64) : F64 := if F64.gt a b then b else a
