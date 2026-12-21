/// The WebGL renderer: a `Mesh` plus a batch plan, submitted as draw calls.
///
/// ## What is here and what is in `geometry.mo`
///
/// Everything in this file is a platform call plus the few decisions that need one:
/// the shader source, the batch plan, the projection, the uploads. The arithmetic
/// lives in `geometry.mo`, which is testable without a GPU -- so a bug here is
/// either a wrong GL call or a wrong batch boundary, and both show up in a smoke
/// test that counts draw calls.
///
/// ## One shader, one vertex format
///
/// Every shape is a textured, coloured triangle, so the whole display list is one
/// shader: sample the atlas, multiply by the vertex colour. A white texel makes a
/// fill a textured triangle, which is what lets a frame be ONE draw call when it
/// neither clips nor changes texture. A shader per shape kind would mean a program
/// switch per shape, which is the thing batching exists to avoid.
///
/// ## The atlas
///
/// A code-point grid: a glyph's coordinate is `(cp % 16, cp / 16) / 16`, which
/// `geometry` emits. This file allocates the texture and fills it white -- see
/// `upload_atlas` for why white and not transparent.
use canopy_paint {Color, ColorBytes, Color.to_bytes}
use canopy::types {Primitive}
use lib::geometry {
    Mesh, Mesh.triangle_count, Vertex, byte_norm, flatten_prims, words_per_vertex,
}
use std::buf {Buf}
use web_wasm::gl {
    GlContext, GlProgram, GlTexture, GlVertexArray, GlBuffer, GlUniform, GlOptions,
    Gl.clear, Gl.context, Gl.program, Gl.use_program, Gl.attrib_location,
    Gl.uniform_location, Gl.uniform1i, Gl.uniform_matrix4, Gl.create_buffer,
    Gl.bind_buffer, Gl.buffer_data_f32, Gl.f32_buf, Gl.create_vertex_array,
    Gl.bind_vertex_array, Gl.vertex_attrib_pointer, Gl.enable_vertex_attrib,
    Gl.draw_arrays, Gl.create_texture, Gl.bind_texture, Gl.active_texture,
    Gl.tex_image_rgba, Gl.tex_filter, Gl.tex_wrap, Gl.viewport, Gl.clear_color,
    Gl.clear, Gl.enable, Gl.blend_func,
    Gl.drawing_buffer_size,
    GlBufferTarget, GlUsage, GlAttribType, GlPrimitive, GlTextureTarget, GlFilter,
    GlWrap, GlCap, GlClear, GlBlendFactor,
}
use web_wasm::types {Node}

// ═══ Shaders ═══
//
// GLSL ES 1.00, which is what `WebGL1` guarantees. `attribute`/`varying` rather than
// `in`/`out` is not a style choice: a `WebGL1` context rejects the newer spellings,
// and this renderer targets the context every browser has.
//
// The source is assembled with `String.concat` rather than written as one raw
// string, because GLSL needs real newlines and an `r"..."` literal would carry
// literal backslash-n.

/// Position through a projection, everything else straight through.
///
/// The projection is a `mat4` uniform rather than baked into the vertices, so a
/// resize is one `uniform_matrix4` and no buffer rebuild -- which is why the CPU
/// rasterizer needs a damage diff and this does not.
///
/// Assembled from a LINE LIST rather than a `String.concat` chain: GLSL needs real
/// newlines, a raw string would carry literal backslash-n, and a hand-balanced chain
/// of nested calls is a paren-counting exercise that produced exactly the bug this
/// comment replaced (an unbalanced chain parses as a call to a non-existent def).
pub def vertex_shader : String := join_lines [
    "attribute vec2 a_pos;",
    "attribute vec2 a_uv;",
    "attribute vec4 a_color;",
    "uniform mat4 u_proj;",
    "varying vec2 v_uv;",
    "varying vec4 v_color;",
    "void main() {",
    "    v_uv = a_uv;",
    "    v_color = a_color;",
    "    gl_Position = u_proj * vec4(a_pos, 0.0, 1.0);",
    "}",
]

/// The atlas texel times the vertex colour.
///
/// A white texel is what a fill samples, so "fill" is not a shader branch -- it is a
/// white texel and a vertex colour, which is what keeps text and fills in one batch.
pub def fragment_shader : String := join_lines [
    "precision mediump float;",
    "uniform sampler2D u_atlas;",
    "varying vec2 v_uv;",
    "varying vec4 v_color;",
    "void main() {",
    "    vec4 texel = texture2D(u_atlas, v_uv);",
    "    gl_FragColor = texel * v_color;",
    "}",
]

/// `lines` joined by newlines, with a trailing one.
#[terminating]
pub def join_lines (lines : List String) : String :=
    match lines {
        List.empty => "",
        List.cons l rest => String.concat l (String.concat "\n" (join_lines rest)),
    }

// ═══ The projection ═══

/// An orthographic projection from logical pixels (`0,0` top-left, y down) into clip
/// space (`-1..1`, y up).
///
/// Column-major, which is what `uniformMatrix4fv` with `transpose = false` wants.
/// Getting that wrong is the classic "everything is transposed and therefore
/// invisible" bug, so the layout is written out rather than assembled inline.
pub def projection (width : F64) (height : F64) : List F64 :=
    let w : F64 := if F64.gt width 0.0 then width else 1.0 in
    let h : F64 := if F64.gt height 0.0 then height else 1.0 in
    [2.0 / w, 0.0, 0.0, 0.0,
        0.0, -2.0 / h, 0.0, 0.0,
        0.0, 0.0, 1.0, 0.0,
        -1.0, 1.0, 0.0, 1.0]

// ═══ Stats ═══

/// What one frame cost, which is what a smoke test can assert on.
pub struct Stats {
    triangles : I64,
    draws : I64,
}

/// `Stats` IS `Copy`: two `I64`s, read by whatever reports them.
pub instance Copy Stats {
    def copy (s : Stats) : Pair Stats Stats := Pair.pair s s
}

pub def Stats.triangles (s : Stats) : I64 := triangles_in s
pub def Stats.draws (s : Stats) : I64 := draws_in s

/// The triangle count, read through a def whose return type the checker knows.
///
/// `s.triangles` inline miscompiled in the wasm build: the field read needs a KNOWN
/// record type, and a `Stats` that arrived through an `IO` result does not carry one --
/// the same "give the shape a declared type" rule AGENTS.md gives for struct literals and
/// match patterns. Reading through a def with `: I64` is what fixes it.
def triangles_in (s : Stats) : I64 := s.triangles

def draws_in (s : Stats) : I64 := s.draws

// ═══ The renderer ═══

/// A GL renderer: the context, the program, and the buffers they read.
///
/// `GlContext` is `#[opaque]` and not `Copy`, so this struct is not either, which is
/// correct: a renderer is a resource with a lifetime, and copying it would give two
/// names for one GPU buffer.
pub struct GlRenderer {
    ctx : GlContext,
    program : GlProgram,
    vao : GlVertexArray,
    buffer : GlBuffer,
    atlas : GlTexture,
    proj_loc : GlUniform,
    atlas_loc : GlUniform,
    width : I64,
    height : I64,
}

pub def GlRenderer.program (r : GlRenderer) : GlProgram := r.program
pub def GlRenderer.context (r : GlRenderer) : GlContext := r.ctx
pub def GlRenderer.size (r : GlRenderer) : Pair I64 I64 := Pair.pair r.width r.height

/// A renderer, or nothing.
///
/// A NAME rather than `Option GlRenderer` written at each use site, because a def's
/// return type must be a bare name or an application whose ARGUMENTS are
/// parenthesized -- and `IO (Option GlRenderer)` is one level too deep for the
/// parser. The same constraint is why `canopy_desktop`'s `Message` and
/// `canopy_web`'s `Loop` are single-constructor `type`s.
pub type MaybeRenderer {
    maybe_renderer (r : Option GlRenderer),
}

/// `m` holding `r`.
pub def just_created (r : GlRenderer) : MaybeRenderer :=
    MaybeRenderer.maybe_renderer (Option.some r)

/// `m` holding nothing.
pub def nothing_created (u : Unit) : MaybeRenderer :=
    MaybeRenderer.maybe_renderer Option.none

/// The renderer inside, if there is one.
pub def MaybeRenderer.item (m : MaybeRenderer) : Option GlRenderer :=
    match m { MaybeRenderer.maybe_renderer r => r }

/// Compile the program, make the resources, and fill the atlas.
///
/// `Option.none` when the context or the program is unavailable, which a caller can
/// tell apart from a blank frame: a `WebGL` canvas that lost its context must not
/// look like a UI that drew nothing.
pub def GlRenderer.create (canvas : Node) : IO (MaybeRenderer) := do {
    let maybe <- Gl.context canvas GlOptions.default;
    match maybe {
        Option.none => IO.pure (nothing_created unit),
        Option.some ctx => with_program ctx,
    }
}

/// The program, once the context exists.
def with_program (ctx : GlContext) : IO (MaybeRenderer) := do {
    let prog <- Gl.program ctx vertex_shader fragment_shader;
    match prog {
        Result.err why => report why,
        Result.ok p => finish_create ctx p,
    }
}

/// A shader or link failure, printed rather than swallowed: a program that will not
/// link produces a blank canvas and no other symptom.
def report (why : String) : IO (MaybeRenderer) := do {
    IO.println (String.concat "canopy_gl: program failed: " why);
    IO.pure (nothing_created unit)
}

/// A `Parts` from its pieces.
def parts_of (p : GlProgram) (vao : GlVertexArray) (vbuf : GlBuffer)
    (atlas_one : GlTexture) (proj_loc : GlUniform) : Parts :=
    let q : Parts := {
        p := p, vao := vao, vbuf := vbuf, atlas_one := atlas_one, proj_loc := proj_loc,
    } in q

/// The resources, once the program links.
def finish_create (ctx : GlContext) (p : GlProgram) : IO (MaybeRenderer) := do {
    let vao_maybe <- Gl.create_vertex_array ctx;
    match vao_maybe {
        Option.none => IO.pure (nothing_created unit),
        Option.some vao => do {
            let vbuf <- Gl.create_buffer ctx;
            let atlas_tex <- Gl.create_texture ctx;
            let proj_maybe <- Gl.uniform_location ctx p "u_proj";
            match proj_maybe {
                Option.none => IO.pure (nothing_created unit),
                Option.some proj_loc => bind_atlas_uniform ctx (parts_of p vao vbuf atlas_tex proj_loc),
            }
        },
    }
}

/// The resources `create` has made, so the two continuations take one argument.
pub struct Parts {
    p : GlProgram,
    vao : GlVertexArray,
    vbuf : GlBuffer,
    atlas_one : GlTexture,
    proj_loc : GlUniform,
}

def bind_atlas_uniform (ctx : GlContext) (pp : Parts) : IO (MaybeRenderer) := do {
    let p : GlProgram := pp.p;
    let atlas_maybe <- Gl.uniform_location ctx p "u_atlas";
    match atlas_maybe {
        Option.none => IO.pure (nothing_created unit),
        Option.some at_loc => do {
            let size <- Gl.drawing_buffer_size ctx;
            match size {
                Pair.pair w h => finish_parts ctx pp at_loc w h,
            }
        },
    }
}

/// The renderer value, once every piece exists.
def finish_parts (ctx : GlContext) (pp : Parts) (at_loc : GlUniform) (w : I64) (h : I64)
    : IO (MaybeRenderer) := do {
    let r : GlRenderer := gl_renderer_of ctx pp at_loc w h;
    let _ <- setup r;
    IO.pure (just_created r)
}

/// A `GlRenderer` from its pieces -- the struct literal lives in ONE def so the
/// nesting is invisible above it (and a six-field literal in an expression position
/// is the shape AGENTS.md warns about).
def gl_renderer_of (ctx : GlContext) (pp : Parts) (at_loc : GlUniform) (w : I64) (h : I64)
    : GlRenderer :=
    let r : GlRenderer := {
        ctx := ctx, program := pp.p, vao := pp.vao, buffer := pp.vbuf, atlas := pp.atlas_one,
        proj_loc := pp.proj_loc, atlas_loc := at_loc, width := w, height := h,
    } in r

/// Blend on, the program in use, the atlas bound, and its texel uploaded.
///
/// The white texel is what makes a fill a textured triangle: every fill vertex
/// carries a texture coordinate into it and a colour, so one shader draws both.
/// Uploading it here rather than per frame is the difference between a texture
/// upload per frame and one over a renderer's lifetime.
def setup (r : GlRenderer) : IO Unit := do {
    let _ <- Gl.enable r.ctx GlCap.blend;
    Gl.blend_func r.ctx GlBlendFactor.src_alpha GlBlendFactor.one_minus_src_alpha;
    Gl.use_program r.ctx r.program;
    Gl.bind_texture r.ctx GlTextureTarget.texture_2d r.atlas;
    Gl.active_texture r.ctx 0i64;
    Gl.uniform1i r.ctx r.atlas_loc 0i64;
    upload_atlas r.ctx
}

/// A 16x16 WHITE block.
///
/// White rather than transparent, deliberately: an all-transparent atlas would make
/// every FILL invisible (the shader multiplies by the texel), a whole-frame failure
/// for a missing glyph table. White makes a missing glyph a filled box, which is
/// visible, local and diagnosable -- the same trade the CPU rasterizer's placeholder
/// makes.
def upload_atlas (ctx : GlContext) : IO Unit := do {
    let px <- atlas_bytes unit;
    let _ <- Gl.tex_image_rgba ctx GlTextureTarget.texture_2d 16i64 16i64 (Shared.of px);
    Gl.tex_filter ctx GlTextureTarget.texture_2d GlFilter.nearest GlFilter.nearest;
    Gl.tex_wrap ctx GlTextureTarget.texture_2d GlWrap.clamp_to_edge GlWrap.clamp_to_edge;
    IO.pure Unit.unit
}

/// `16 * 16` opaque white pixels.
def atlas_bytes (u : Unit) : IO (Buf U8) := do {
    let b <- Buf.new_u8 1024i64;
    let filled <- fill_white b 0i64;
    IO.pure filled
}

/// Threads the owned handle and answers it, so `atlas_bytes` can hand the
/// buffer to `Gl.tex_image_rgba` wrapped in `Shared.of` once.
#[terminating]
def fill_white (b : Buf U8) (i : I64) : IO (Buf U8) :=
    if I64.lt 1023i64 i
    then IO.pure b
    else do {
        let b2 := Buf.set_u8_own b i 255u8;
        fill_white b2 (I64.add i 1i64)
    }

/// Set the viewport, which is what a resize needs.
pub def GlRenderer.resize (r : GlRenderer) (w : I64) (h : I64) : IO Unit :=
    Gl.viewport r.ctx 0i64 0i64 w h

/// Clear to a colour, which is what a frame starts with.
pub def GlRenderer.clear (r : GlRenderer) (c : Color) : IO Unit := do {
    let cb : ColorBytes := Color.to_bytes c;
    // Read the four channels through a named record first. Four projections of
    // one `ColorBytes` inline in a call's argument list is the shape the
    // bootstrap host types as `<unknown>` here (`type mismatch: `<unknown>` vs.
    // `Color``); `Vertex.at` in `geometry.mo` already takes this route.
    let rgba : ColorBytes := { r := cb.r, g := cb.g, b := cb.b, a := cb.a };
    Gl.clear_color r.ctx (byte_norm rgba.r) (byte_norm rgba.g) (byte_norm rgba.b) (byte_norm rgba.a);
    Gl.clear r.ctx (clear_color_only unit)
}

/// "Clear the colour buffer", and nothing else.
def clear_color_only (u : Unit) : GlClear :=
    let c : GlClear := { color := true, depth := false, stencil := false } in c

/// Draw a display list: flatten, upload once, and issue one call for the mesh.
///
/// The ORDER is not incidental. Flattening resolves clips and translates into
/// geometry; the upload happens once for the WHOLE mesh, so the draw is a vertex
/// count. A renderer that re-uploaded per widget would spend the frame in
/// `bufferSubData`, which is the mistake a batched design exists to avoid.
pub def GlRenderer.draw (r : GlRenderer) (prims : List Primitive) : IO Stats :=
    GlRenderer.draw_mesh r (flatten_prims prims)

/// Draw an already-flattened mesh.
pub def GlRenderer.draw_mesh (r : GlRenderer) (m : Mesh) : IO Stats :=
    if I64.lt (Mesh.triangle_count m) 1i64
    then no_stats unit
    else do {
        let packed <- pack_vertices m;
        let _ <- upload r packed;
        let _ <- Gl.draw_arrays r.ctx GlPrimitive.triangles 0i64
            (I64.mul (Mesh.triangle_count m) 3i64);
        stats_of (Mesh.triangle_count m) 1i64
    }

/// A frame that drew nothing.
def no_stats (u : Unit) : IO Stats :=
    let s : Stats := { triangles := 0i64, draws := 0i64 } in
    IO.pure s

def stats_of (tris : I64) (draws : I64) : IO Stats :=
    let s : Stats := { triangles := tris, draws := draws } in
    IO.pure s

/// Upload the vertices, then set the pointers and the projection.
///
/// ONE draw call for the whole mesh: the batched design's point is that a frame of a
/// thousand widgets is one `drawArrays`, and a mesh that never clips is exactly that.
/// A clip boundary would need a `scissor` per run, which is the extension point this
/// file names rather than implements -- `geometry` already records the clip stack,
/// so the data is there when a scissor pass is written.
def upload (r : GlRenderer) (packed : Buf F32) : IO Unit := do {
    Gl.bind_vertex_array r.ctx r.vao;
    Gl.bind_buffer r.ctx GlBufferTarget.array r.buffer;
    let _ <- Gl.buffer_data_f32 r.ctx GlBufferTarget.array (Shared.of packed)
        GlUsage.dynamic_draw;
    set_attribs r
}

/// Position, uv and colour pointers, plus the projection uniform. They are the same
/// for every draw, so this runs once per frame.
///
/// The stride is `words_per_vertex * 4` bytes and the offsets are 0, 8 and 16:
/// `vec2` then `vec2` then `vec4` of `f32`, which is `geometry`'s vertex order and
/// the only place the two files have to agree on a number.
def set_attribs (r : GlRenderer) : IO Unit := do {
    let stride : I64 := I64.mul words_per_vertex 4i64;
    let pos <- attrib_or_zero r.ctx r.program "a_pos";
    let _ <- Gl.enable_vertex_attrib r.ctx pos;
    Gl.vertex_attrib_pointer r.ctx pos 2i64 GlAttribType.f32 false stride 0i64;
    let uv <- attrib_or_zero r.ctx r.program "a_uv";
    let _ <- Gl.enable_vertex_attrib r.ctx uv;
    Gl.vertex_attrib_pointer r.ctx uv 2i64 GlAttribType.f32 false stride 8i64;
    let col <- attrib_or_zero r.ctx r.program "a_color";
    let _ <- Gl.enable_vertex_attrib r.ctx col;
    Gl.vertex_attrib_pointer r.ctx col 4i64 GlAttribType.f32 false stride 16i64;
    let mat : Buf F32 <- Gl.f32_buf (projection (I64.to_f64 r.width) (I64.to_f64 r.height));
    let _ <- Gl.uniform_matrix4 r.ctx r.proj_loc (Shared.of mat);
    IO.pure Unit.unit
}

/// An attribute's location, or 0 -- `-1` is "not found", and
/// `vertexAttribPointer` with `-1` is a GL error that fails the draw.
def attrib_or_zero (ctx : GlContext) (p : GlProgram) (name : String) : IO I64 := do {
    let found <- Gl.attrib_location ctx p name;
    match found {
        Option.some i => IO.pure i,
        Option.none => IO.pure 0i64,
    }
}

/// A mesh's vertices as a `Buf F32` in the attribute order the shader declares.
def pack_vertices (m : Mesh) : IO (Buf F32) := do {
    let xs : List F64 := vertex_words (Mesh.verts m);
    Gl.f32_buf xs
}

/// A vertex list as a flat `F64` list, in the attribute order the shader declares:
/// position, uv, colour.
#[terminating]
def vertex_words (verts : List Vertex) : List F64 :=
    match verts {
        List.empty => List.empty,
        List.cons v rest =>
            List.cons v.x (List.cons v.y (List.cons v.u (List.cons v.v
                (List.cons v.r (List.cons v.g (List.cons v.b (List.cons v.a
                    (vertex_words rest))))))))
    }
