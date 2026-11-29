// `canopy_text`'s library root -- bare `use canopy_text` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.
//
// The layered story a caller sees: `Font.parse` a byte source, `Font.glyph` a
// code point, `Font.outline` an `Outline`, `outline_paths` a `List PathCmd`, and
// `Font.metrics` a measurer for `canopy_layout`. `Bytes`, `Sfnt`, `Cmap`,
// `Metrics`, `Glyf` and `Kern` are re-exported because the tests address them
// directly -- a parse test wants to assert on a table's directory entry, not only
// on the finished font.

pub use lib::bytes {Bytes, Bytes.of_list, Bytes.of_array, Bytes.length, Bytes.at, tag_of}

pub use lib::sfnt {FontKind, Sfnt, Sfnt.parse, Sfnt.find, Sfnt.has, Sfnt.kind_of}

pub use lib::metrics {
    Metrics, Metrics.parse, Metrics.advance, Metrics.lsb, Metrics.glyph_range,
    Metrics.line_units, Metrics.scale, Offset.or_zero,
}

pub use lib::cmap {
    Cmap, Cmap.parse, Cmap.lookup, Cmap.format4, Cmap.format6, Cmap.format12,
    Cmap.subtable_lookup, Cmap.preferred, Cmap.first_subtable,
}

pub use lib::glyf {
    OutlinePoint, OutlinePoint.mk_point, Outline, Outline.contours, Outline.points, Outline.empty,
    Glyf.glyph_outline, Glyf.simple_outline, Glyf.composite_outline,
}

pub use lib::kern {Kern, Kern.parse, Kern.lookup, Kern.pair_count, Kern.empty}

pub use lib::font {
    Font, Font.parse, Font.glyph, Font.advance_units, Font.advance, Font.kern_units,
    Font.outline, Font.line_height, Font.ascent, Font.descent, Font.units_per_em,
    Font.num_glyphs, Font.measure, Font.prefix_width, Font.kind, codepoint_at, byte_at,
}

pub use lib::shape {
    Glyph, Glyph.gid, Glyph.x, Glyph.advance, Shaped, Shaped.glyphs, Shaped.width, Shaped.units, Shaped.ascent,
    Shaped.line_height, shape, shape_plain, shape_width, scaled,
}

pub use lib::linebreak {
    Line, Line.text, Line.width, Line.byte_offset,
    wrap, wrap_count, text_height, longest_line, wrap_widths, breaks, is_space,
    Font.text_metrics,
}

pub use lib::paths {
    contours_to_paths, outline_paths, scale_paths, translate_paths, outline_at,
}

pub use lib::bundled {bytes, font, metrics}
