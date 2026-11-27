// `canopy_paint`'s library root -- bare `use canopy_paint` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.

pub use lib::paths {PathCmd, PathCmd.end_point, PathCmd.is_segment, PathCmd.point_count}

pub use lib::color {
    Color, Color.rgb, Color.grey, Color.black, Color.white, Color.transparent,
    Color.with_alpha, Color.mix, Color.to_bytes, Color.beq,
    ColorBytes, ColorBytes.beq,
}
