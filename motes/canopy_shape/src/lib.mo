// `canopy_shape`'s library root -- bare `use canopy_shape` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.
//
// The story a caller sees: `Shape.load` a font's bytes into a `Face`,
// `Shape.shape` that face's text into a `canopy_text::Shaped`, and
// `canopy_raster` draws it with no change because the type is the one it already
// consumes. See `shape.mo`'s header for what comes back that `canopy_text`
// cannot produce, and for why there is no `TextMetrics` adapter here.

// The C declarations are exported so a test can assert on the ABI directly
// (`record_bytes`, the direction codes, the version string) without reaching
// into a private module -- and so a future `canopy_shape`-adjacent mote can
// reuse one binding rather than re-declaring HarfBuzz.
pub use lib::ffi {
    hb_version_string, hb_blob_create, hb_blob_destroy, hb_blob_get_length,
    hb_blob_get_data, hb_face_create, hb_face_destroy, hb_face_get_upem,
    hb_face_get_glyph_count, hb_font_create, hb_font_destroy, hb_font_set_scale,
    hb_font_get_h_extents, hb_buffer_create, hb_buffer_destroy, hb_buffer_add_utf8,
    hb_buffer_set_direction, hb_buffer_set_script, hb_buffer_set_language,
    hb_buffer_guess_segment_properties, hb_buffer_get_length, hb_shape,
    hb_buffer_get_glyph_infos, hb_buffer_get_glyph_positions,
}

pub use lib::shape {
    Direction, Face, Face.upem, Face.glyph_count, Face.ascent_units,
    Face.descent_units, Face.ascent, Face.line_height,
    version, load, shape_run, shaped_size,
}
