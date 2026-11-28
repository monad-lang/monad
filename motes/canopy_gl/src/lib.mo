use canopy {Primitive}

// `canopy_gl`'s library root -- bare `use canopy_gl` resolves here.
//
// Canopy's GPU backend. `geometry.mo` flattens the same `Primitive` display list
// `canopy_raster` walks into triangles, and `gl.mo` submits them to WebGL.
//
// The split is the point. Everything a GPU backend can get WRONG that a compiler
// cannot catch -- a clip stack resolved incorrectly, a rounded rect with a hole, a
// fan walked the wrong way so its triangles face away from the camera -- is pure
// arithmetic over vertices, and this package's tests assert on vertices. What is
// left in `gl.mo` is shader source, buffer uploads and draw calls, which is as
// small as the platform allows and is covered by the wasm smoke gate.
//
// ## What the two backends share
//
// Everything above the display list: the element tree, the router, the theme, the
// damage diff. A `canopy` app does not choose a backend until its `main`, and a
// build that wants the GPU swaps `canopy_raster::draw_with` for
// `canopy_gl::render`. That is the whole claim Phase 8 makes.
pub use lib::geometry {
    Mesh.triangle_count, flatten_prims, Vertex, Vertex.at, Vertex.flat, Mesh, Mesh.empty, Mesh.verts, Mesh.clips,
    Mesh.triangle_count, flatten_prims, flatten_at, offset, add_mesh, quad_mesh, round_mesh,
    mesh_of, fan_of, arc_pts, corner_segments, tau, ring_mesh, path_mesh, text_mesh,
    image_mesh, min_f, byte_norm, words_per_vertex, batch_boundaries, point_vertex,
    glyph_quad, path_points, bar,
}

/// How many triangles a display list flattens to, without a renderer.
///
/// A convenience so a caller (or a gate) can assert on GEOMETRY alone: a triangle count
/// of zero and a context failure are different bugs, and folding them into one number
/// hides which happened.
pub def flattened_triangles (prims : List Primitive) : I64 :=
    Mesh.triangle_count (flatten_prims prims)

pub use lib::gl {
    GlRenderer, GlRenderer.create, GlRenderer.program, GlRenderer.context,
    GlRenderer.size, GlRenderer.resize, GlRenderer.clear, GlRenderer.draw,
    GlRenderer.draw_mesh, Stats, Stats.triangles, Stats.draws, MaybeRenderer,
    MaybeRenderer.item, just_created, nothing_created,
    vertex_shader, fragment_shader, projection, join_lines,
}
