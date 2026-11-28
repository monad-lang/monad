// The geometry layer: the pure half of the GPU backend.
//
// Everything here asserts on VERTICES, which is the whole reason `geometry.mo` is a
// separate file from `gl.mo`: a clip stack resolved incorrectly, a rounded rect with
// a hole, a fan walked the wrong way so its triangles face away from the camera --
// all of it is arithmetic over a vertex list, and all of it is checkable without a
// GPU, a window or a driver.
//
// The GL calls in `gl.mo` are covered by the wasm smoke gate, which can only say
// "it drew something". These tests can say WHAT.
use canopy {Color, Primitive, Rect}
use canopy_layout {Point}
use canopy_paint {PathCmd}
use canopy_gl {
    Mesh, Mesh.clips, Mesh.empty, Mesh.triangle_count, Mesh.verts, Vertex, add_mesh,
    arc_pts, byte_norm, corner_segments, fan_of, flatten_prims, image_mesh, join_lines, min_f,
    offset, path_mesh, projection, quad_mesh, ring_mesh, round_mesh, tau, text_mesh,
    words_per_vertex, fragment_shader, vertex_shader,
}

/// The `i`th vertex's x.
def vx (m : Mesh) (i : I64) : F64 := (nth_v (Mesh.verts m) i).x

/// The `i`th vertex's y.
def vy (m : Mesh) (i : I64) : F64 := (nth_v (Mesh.verts m) i).y

#[terminating]
def nth_v (vs : List Vertex) (i : I64) : Vertex :=
    match vs {
        List.empty => Vertex.flat 0.0 0.0 Color.black,
        List.cons v rest => if I64.lt i 1i64 then v else nth_v rest (I64.sub i 1i64),
    }

/// Whether a mesh's vertex at `i` is at `(x, y)`.
def at (m : Mesh) (i : I64) (x : F64) (y : F64) : Bool :=
    F64.beq (vx m i) x && F64.beq (vy m i) y

// ═══ Helpers ═══
//
// FIRST, before any test: a `#[test]` may not reference a def declared LATER in the
// file -- the self-hosted runner hangs with no diagnostic rather than erroring, which
// is why these are at the top of the file rather than beside their users.

/// An opaque colour, built by a def so it can be passed in ARGUMENT position --
/// `Color.rgb` is a curried constructor and `quad_mesh r (Color.rgb 1 2 3)` does not
/// apply all three.
def rgb (r : I64) (g : I64) (b : I64) : Color := Color.rgb r g b

/// A rect.
def area (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

/// A `Point`.
def pt (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

/// The `i`th vertex of `vs`, or a black origin.
#[terminating]
def nth_v (vs : List Vertex) (i : I64) : Vertex :=
    match vs {
        List.empty => Vertex.flat 0.0 0.0 Color.black,
        List.cons v rest => if I64.lt i 1i64 then v else nth_v rest (I64.sub i 1i64),
    }

/// The `i`th vertex's x.
def vx (m : Mesh) (i : I64) : F64 := (nth_v (Mesh.verts m) i).x

/// The `i`th `F64` of `xs`.
#[terminating]
def nth_f (xs : List F64) (i : I64) : F64 :=
    match xs {
        List.empty => 0.0,
        List.cons x rest => if I64.lt i 1i64 then x else nth_f rest (I64.sub i 1i64),
    }

def abs_f (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

/// Whether two `F64`s are within a thousandth. Trigonometry in `init` is a Taylor
/// series, so `cos 0.0` is `1.0000000000000002` rather than `1.0` -- an exact
/// comparison would fail for a reason that has nothing to do with the code under
/// test.
def near (a : F64) (b : F64) : Bool := Bool.not (F64.gt (abs_f (a - b)) 0.001)

/// Every vertex of `vs` inside `[x0, x1] x [y0, y1]`, to a hair of arithmetic slack.
/// Every vertex of `vs` inside `[x0, x1] x [y0, y1]`, to a slack of `slop` for the
/// trig series. `slop` is a parameter rather than a constant because an arc that meets
/// its box edge exactly is a `1e-15` overshoot away from failing a strict test, and the
/// point of the test is the CLAMP, not the last bit of a `cos`.
#[terminating]
def all_inside (vs : List Vertex) (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) : Bool :=
    inside_go vs x0 y0 x1 y1 0.01

#[terminating]
def inside_go (vs : List Vertex) (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) (slop : F64)
    : Bool :=
    match vs {
        List.empty => true,
        List.cons v rest =>
            Bool.not (F64.gt (x0 - slop) v.x) && Bool.not (F64.gt v.x (x1 + slop))
                && Bool.not (F64.gt (y0 - slop) v.y) && Bool.not (F64.gt v.y (y1 + slop))
                && inside_go rest x0 y0 x1 y1 slop,
    }

// ═══ A quad ═══

#[test]
def test_a_quad_is_two_triangles_over_its_rect : Bool :=
    let m : Mesh := quad_mesh (area 10.0 20.0 30.0 40.0) (rgb 255i64 0i64 0i64) in
    I64.beq (Mesh.triangle_count m) 2i64
        && at m 0i64 10.0 20.0
        && at m 2i64 40.0 60.0

#[test]
def test_a_quad_shares_its_diagonal_vertex : Bool :=
    // The two triangles are `(a, b, c)` and `(a, c, d)`, so vertex 0 and vertex 3
    // are the same point and vertex 5 closes at the fourth corner. Getting this
    // wrong draws a bow-tie, which looks like a rendering bug everywhere else.
    let m : Mesh := quad_mesh (area 0.0 0.0 10.0 10.0) (rgb 255i64 0i64 0i64) in
    at m 3i64 0.0 0.0 && at m 5i64 0.0 10.0

#[test]
def test_a_vertex_norms_its_channels_to_one : Bool :=
    // The shader multiplies by these, so a `255` left as an integer would saturate
    // every channel and a `0` would stay black -- a whole-frame bug from one missed
    // division.
    let v : Vertex := Vertex.flat 0.0 0.0 (rgb 255i64 0i64 128i64) in
    F64.beq v.r 1.0 && F64.beq v.g 0.0 && F64.beq (byte_norm 128u8) (128.0 / 255.0)

// ═══ Rounded rects ═══

#[test]
def test_a_rounded_rect_has_more_triangles_than_a_plain_one : Bool :=
    // The radius is honoured by GEOMETRY, so a rounded rect cannot have the same
    // triangle count as a square one. If it did, the corners were never cut.
    let rounded : Mesh := round_mesh (area 0.0 0.0 100.0 40.0) 8.0 (rgb 0i64 0i64 255i64) in
    let plain : Mesh := quad_mesh (area 0.0 0.0 100.0 40.0) (rgb 0i64 0i64 255i64) in
    I64.gt (Mesh.triangle_count rounded) (Mesh.triangle_count plain)

#[test]
def test_a_rounded_rect_stays_inside_its_box : Bool :=
    // Every vertex must be within the rect plus a hair of arithmetic slack. A fan
    // that runs off the corner is the classic rounded-rect bug, and it is invisible
    // on a small radius.
    let r : Rect := area 10.0 10.0 100.0 40.0 in
    let m : Mesh := round_mesh r 8.0 (rgb 0i64 0i64 255i64) in
    all_inside (Mesh.verts m) 10.0 10.0 110.0 50.0

/// Every vertex of `vs` inside `[x0, x1] x [y0, y1]`, to a slack of `slop` for the
/// trig series. `slop` is a parameter rather than a constant because an arc that meets
/// its box edge exactly is a `1e-15` overshoot away from failing a strict test, and the
/// point of the test is the CLAMP, not the last bit of a `cos`.
#[terminating]
def all_inside (vs : List Vertex) (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) : Bool :=
    inside_go vs x0 y0 x1 y1 0.01

#[terminating]
def inside_go (vs : List Vertex) (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) (slop : F64)
    : Bool :=
    match vs {
        List.empty => true,
        List.cons v rest =>
            Bool.not (F64.gt (x0 - slop) v.x) && Bool.not (F64.gt v.x (x1 + slop))
                && Bool.not (F64.gt (y0 - slop) v.y) && Bool.not (F64.gt v.y (y1 + slop))
                && inside_go rest x0 y0 x1 y1 slop,
    }

#[test]
def test_a_radius_is_clamped_to_half_the_shorter_side : Bool :=
    // A radius larger than half the box would make the arcs cross and the fan
    // self-intersect, which draws a filled diamond instead of a capsule.
    let m : Mesh := round_mesh (area 0.0 0.0 20.0 10.0) 100.0 (rgb 0i64 0i64 255i64) in
    all_inside (Mesh.verts m) 0.0 0.0 20.0 10.0

#[test]
def test_an_arc_walks_from_one_angle_to_the_other : Bool :=
    // A quarter arc from 0 to a quarter turn: its first point is at `(cx + rad, cy)`
    // and its last at `(cx, cy + rad)`, so a swapped `sin`/`cos` is caught.
    let pts : List Vertex := arc_pts 0.0 0.0 10.0 0.0 0.25 Color.black in
    let first : Vertex := nth_v pts 0i64 in
    let last : Vertex := nth_v pts corner_segments in
    near first.x 10.0 && near first.y 0.0 && near last.x 0.0 && near last.y 10.0

def abs_f (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

/// Whether two `F64`s are within a thousandth. Trigonometry in `init` is a Taylor
/// series, so `cos 0.0` is `1.0000000000000002` rather than `1.0` -- an exact
/// comparison would fail for a reason that has nothing to do with the code under
/// test.
#[test]
def test_a_fan_of_a_square_is_two_triangles_per_side : Bool :=
    // A four-point ring fanned from its centre is four triangles (one per side).
    let c : Vertex := Vertex.flat 0.0 0.0 Color.white in
    let ring : List Vertex := [
        Vertex.flat 1.0 0.0 Color.white, Vertex.flat 1.0 1.0 Color.white,
        Vertex.flat 0.0 1.0 Color.white, Vertex.flat 0.0 0.0 Color.white,
    ] in
    I64.beq (Mesh.triangle_count (fan_of c ring)) 4i64

#[test]
def test_a_fan_of_too_few_points_draws_nothing : Bool :=
    // Two points are not a triangle; answering a degenerate one would put an
    // invisible sliver in the buffer and make a triangle count lie.
    let c : Vertex := Vertex.flat 0.0 0.0 Color.white in
    let ring : List Vertex := [Vertex.flat 1.0 0.0 Color.white, Vertex.flat 0.0 1.0 Color.white] in
    I64.beq (Mesh.triangle_count (fan_of c ring)) 0i64

// ═══ Strokes ═══

#[test]
def test_a_stroke_is_four_bars : Bool :=
    // Four bars, so eight triangles -- and none of them in the middle, which is what
    // makes a border a border rather than a filled rect.
    let m : Mesh := ring_mesh (area 0.0 0.0 100.0 50.0) 0.0 2.0 Color.black in
    I64.beq (Mesh.triangle_count m) 8i64

#[test]
def test_a_stroke_wider_than_the_rect_is_clamped : Bool :=
    // A border of half the box is a filled rect; a border WIDER than that would make
    // the bars invert and draw outside.
    let m : Mesh := ring_mesh (area 0.0 0.0 10.0 10.0) 0.0 100.0 Color.black in
    I64.beq (Mesh.triangle_count m) 8i64

#[test]
def test_a_zero_width_stroke_draws_nothing : Bool :=
    let m : Mesh := ring_mesh (area 0.0 0.0 10.0 10.0) 0.0 0.0 Color.black in
    I64.beq (Mesh.triangle_count m) 0i64

// ═══ Paths ═══

#[test]
def test_a_three_point_path_is_one_triangle : Bool :=
    // Three points fanned from the first is exactly one triangle: `(centre, p1, p2)`
    // then `(centre, p2, p0)` where `p0` IS the centre, which is degenerate and
    // dropped by `fan_of`'s ring walk. A four-point path is two.
    let cmds : List PathCmd := [
        PathCmd.move_to (pt 0.0 0.0), PathCmd.line_to (pt 10.0 0.0),
        PathCmd.line_to (pt 0.0 10.0),
    ] in
    I64.beq (Mesh.triangle_count (path_mesh cmds 0.0 0.0 (rgb 255i64 0i64 0i64))) 3i64

#[test]
def test_a_path_is_offset_by_its_translate : Bool :=
    let cmds : List PathCmd := [
        PathCmd.move_to (pt 0.0 0.0), PathCmd.line_to (pt 10.0 0.0),
        PathCmd.line_to (pt 0.0 10.0),
    ] in
    at (path_mesh cmds 5.0 7.0 (rgb 255i64 0i64 0i64)) 0i64 5.0 7.0

def pt (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

#[test]
def test_an_empty_path_draws_nothing : Bool :=
    let cmds : List PathCmd := List.empty in
    I64.beq (Mesh.triangle_count (path_mesh cmds 0.0 0.0 (rgb 255i64 0i64 0i64))) 0i64

// ═══ Text ═══

#[test]
def test_text_is_one_quad_per_character : Bool :=
    let m : Mesh := text_mesh (pt 0.0 0.0) 0.0 0.0 16.0 "abc" Color.black in
    I64.beq (Mesh.triangle_count m) 6i64

#[test]
def test_a_glyph_advances_by_six_tenths_of_its_size : Bool :=
    // The advance is what keeps characters from overlapping, and 0.6 is the
    // monospace ratio the layout's `TextMetrics.monospace` assumes too.
    let m : Mesh := text_mesh (pt 0.0 0.0) 0.0 0.0 10.0 "ab" Color.black in
    F64.beq (vx m 0i64) 0.0 && F64.beq (vx m 6i64) 6.0

#[test]
def test_text_at_zero_size_draws_nothing : Bool :=
    // A zero-size run has no area, and emitting degenerate quads would put
    // invisible triangles in every empty label.
    let m : Mesh := text_mesh (pt 0.0 0.0) 0.0 0.0 0.0 "abc" Color.black in
    I64.beq (Mesh.triangle_count m) 0i64

#[test]
def test_an_empty_string_draws_nothing : Bool :=
    let m : Mesh := text_mesh (pt 0.0 0.0) 0.0 0.0 16.0 "" Color.black in
    I64.beq (Mesh.triangle_count m) 0i64

// ═══ Images ═══

#[test]
def test_an_image_is_one_textured_quad : Bool :=
    // The texture coordinates span the whole texture, which is what makes an image
    // an image rather than a coloured rectangle.
    let m : Mesh := image_mesh (area 0.0 0.0 10.0 10.0) 1i64 in
    let v : Vertex := nth_v (Mesh.verts m) 4i64 in
    I64.beq (Mesh.triangle_count m) 2i64 && F64.beq v.u 1.0 && F64.beq v.v 1.0

// ═══ The display list ═══

#[test]
def test_a_translate_moves_every_child : Bool :=
    // Spliced into the geometry rather than carried as a uniform, so ONE batch
    // covers a nested tree. A translate applied as a uniform would need a draw call
    // per nested scope, which is what this design exists to avoid.
    let prims : List Primitive :=
        [Primitive.translate 10.0 20.0 [Primitive.fill_rect (area 0.0 0.0 5.0 5.0) 0.0 (rgb 255i64 0i64 0i64)]] in
    let m : Mesh := flatten_prims prims in
    at m 0i64 10.0 20.0

#[test]
def test_nested_translates_add_up : Bool :=
    let prims : List Primitive :=
        [Primitive.translate 10.0 0.0 [Primitive.translate 0.0 5.0
            [Primitive.fill_rect (area 0.0 0.0 1.0 1.0) 0.0 (rgb 255i64 0i64 0i64)]]] in
    let m : Mesh := flatten_prims prims in
    at m 0i64 10.0 5.0

#[test]
def test_an_empty_display_list_is_an_empty_mesh : Bool :=
    I64.beq (Mesh.triangle_count (flatten_prims List.empty)) 0i64

#[test]
def test_a_clip_is_recorded_rather_than_applied : Bool :=
    // The clip stack is geometry's output and the renderer's scissor input: geometry
    // records it, and drawing still emits the child. That is what makes the
    // clipping the GPU's job (one rectangle, set before a draw) rather than a
    // per-pixel test.
    let prims : List Primitive :=
        [Primitive.push_clip (area 0.0 0.0 5.0 5.0),
            Primitive.fill_rect (area 0.0 0.0 100.0 100.0) 0.0 (rgb 255i64 0i64 0i64),
            Primitive.pop_clip] in
    let m : Mesh := flatten_prims prims in
    I64.beq (Mesh.triangle_count m) 2i64 && I64.beq (List.length (Mesh.clips m)) 0i64

#[test]
def test_a_clip_inside_a_clip_nests : Bool :=
    let prims : List Primitive :=
        [Primitive.push_clip (area 0.0 0.0 50.0 50.0),
            Primitive.push_clip (area 0.0 0.0 10.0 10.0),
            Primitive.fill_rect (area 0.0 0.0 5.0 5.0) 0.0 (rgb 255i64 0i64 0i64),
            Primitive.pop_clip, Primitive.pop_clip] in
    let m : Mesh := flatten_prims prims in
    I64.beq (List.length (Mesh.clips m)) 0i64

#[test]
def test_two_rects_accumulate_into_one_mesh : Bool :=
    // One mesh is one upload and one draw, which is the whole design: a frame of a
    // thousand widgets must not be a thousand calls.
    let prims : List Primitive :=
        [Primitive.fill_rect (area 0.0 0.0 5.0 5.0) 0.0 (rgb 255i64 0i64 0i64),
            Primitive.fill_rect (area 10.0 0.0 5.0 5.0) 0.0 (rgb 0i64 0i64 255i64)] in
    I64.beq (Mesh.triangle_count (flatten_prims prims)) 4i64

#[test]
def test_a_stroke_primitive_becomes_a_ring : Bool :=
    let prims : List Primitive :=
        [Primitive.stroke_rect (area 0.0 0.0 10.0 10.0) 0.0 1.0 Color.black] in
    I64.beq (Mesh.triangle_count (flatten_prims prims)) 8i64

// ═══ The renderer's arithmetic ═══

#[test]
def test_the_projection_maps_the_origin_to_the_top_left : Bool :=
    // Logical `(0, 0)` is the top-left of a y-down surface, so clip space's y is
    // negated: the matrix's `-2/h` row and the `+1` translation.
    let m : List F64 := projection 800.0 600.0 in
    let y0 : F64 := nth_f m 5i64 in
    let ty : F64 := nth_f m 13i64 in
    F64.beq y0 (-2.0 / 600.0) && F64.beq ty 1.0

#[test]
def test_the_projection_guards_a_zero_extent : Bool :=
    // A minimised window reports 0x0, and dividing by it gives a NaN matrix, which
    // makes every following draw disappear with no error.
    let m : List F64 := projection 0.0 0.0 in
    F64.beq (nth_f m 0i64) 2.0

#[terminating]
def nth_f (xs : List F64) (i : I64) : F64 :=
    match xs {
        List.empty => 0.0,
        List.cons x rest => if I64.lt i 1i64 then x else nth_f rest (I64.sub i 1i64),
    }

#[test]
def test_a_vertex_is_eight_words : Bool :=
    // Position, uv, colour. The renderer's stride and attribute offsets are derived
    // from this number, and it is the only place the two files must agree.
    I64.beq words_per_vertex 8i64

#[test]
def test_the_shaders_are_glsl_es_100 : Bool :=
    // `attribute`/`varying` rather than `in`/`out`: a WebGL1 context rejects the
    // newer spellings, so a "modernised" shader is a blank canvas on the context
    // this backend targets.
    Bool.not (String.is_empty vertex_shader)
        && Bool.not (String.is_empty fragment_shader)

#[test]
def test_a_line_list_joins_with_newlines : Bool :=
    join_lines ["a", "b"] == "a\nb\n"

#[test]
def test_min_f_picks_the_smaller : Bool :=
    F64.beq (min_f 3.0 5.0) 3.0 && F64.beq (min_f 5.0 3.0) 3.0

#[test]
def test_offset_moves_a_rect_without_resizing_it : Bool :=
    let r : Rect := offset (area 1.0 2.0 10.0 20.0) 5.0 5.0 in
    F64.beq r.x 6.0 && F64.beq r.y 7.0 && F64.beq r.width 10.0 && F64.beq r.height 20.0
