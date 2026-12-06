// `canopy_raster`'s library root -- bare `use canopy_raster` resolves here.
//
// The layering a caller sees: `Canvas.new`, then `draw` (a `Primitive` list into
// the canvas), then `to_ppm` for a golden or `Canvas.buffer` for a shell. The
// intermediate modules are re-exported too, because a test wants to assert on a
// coverage value or a flattened segment, not only on a finished frame.
pub use lib::buffer {
    Canvas, mk_canvas, Canvas.new, Canvas.width, Canvas.height, Canvas.area, Canvas.buffer,
    Canvas.index, Canvas.pixel, Canvas.set_pixel, Canvas.blend, Canvas.clear,
    Canvas.clear_rect, Canvas.fill_pixels, Canvas.blit,
    clamp_i64, mix_channel, mix_alpha, channel_byte,
}

pub use lib::flatten {
    tolerance, max_pieces, Segment, segment, contour, Contour, flatten,
    all_segments, segment_count, contour_count, quad_at, cubic_at,
    Segment.is_horizontal, arc_none,
}

pub use lib::segments {join2, join3, join8}

pub use lib::shapes {
    arc_segments, arc_pieces, is_whole, is_int, fill_rect, fill_rounded_rect, rect_cmds,
    rounded_cmds, square_cmds, rounded_reverse_cmds, stroke_rect, stroke_rounded,
    fill_path_bounds, box, arc_point, arc_cmds,
}

pub use lib::clip {
    Clip, Clip.full, Clip.none, Clip.area, Clip.is_empty, Clip.push, Clip.covers,
    Clip.rows, Clip.cols,
}

pub use lib::ppm {
    header, to_ppm_bytes, pixel_bytes, over_white, write_ppm,
}

// Decoded images: the pixels a `Primitive.image` handle names, the two decoders, and
// the blit that draws one scaled into a rect.
pub use lib::image {
    Image, Image.of_parts, Image.width, Image.height, Image.pixels, Image.is_empty,
    Image.index, Image.pixel, ImageStore, ImageStore.empty, ImageStore.add, ImageStore.find,
    blit_image, source_coord, solid, clamp_i,
}

pub use lib::decode {
    decode, decode_ppm, decode_qoi, byte_at, starts_with, read_number, skip_space, be32,
    QoiRgba, QoiState, QoiTag, qoi_hash, sign2, step_color, wrap8, at_most,
}

pub use lib::raster {
    State, State.start, State.start_with, State.cache, State.clip, State.push, State.pop,
    State.empty, State.with_font,
    State.font, State.with_images, FontSlot, MaskEntry, ShapedRun, draw, draw_with, draw_state, draw_one,
    State.start_cached, State.shaped,
    damage_rects, damage_one,
    shifted, shifted_point, translate_cmds, bounds_rect, glyph_mask, blit_mask,
    blit_mask_slow,
    coverage_byte, coverage_frac, font_key, find_mask, find_shaped,
}

pub use lib::coverage {
    ClipAxis, clip_edge, ClipAxis.inside, ClipAxis.meet, signed_area, clip_axis, clip_pair,
    last_point, nowhere, pixel_area, pixel_coverage, rings_of, point_at, fill_path,
    fill_path_region,
    bounds_of, bounds_of_segments, bounds_of_rect, clamp_bounds,
    bounds_x0, bounds_y0, bounds_x1, bounds_y1,
    Ring, Rings, ring, rings, Rings.count, Rings.to_lists, row_rings, row_coverage,
    rings_and_bounds_of, bounds_of_contours, rings_of_flattened,
}

pub use lib::diff {
    diff, merge, touch, union, same_prim, same_cmd, same_point, same_color,
}
