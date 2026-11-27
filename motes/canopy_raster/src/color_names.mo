/// The three primaries the tests draw with.
///
/// Their own module because a top-level `def red : Color := Color.rgb ...` in a TEST
/// module compiles to a call in the module's initializer that self-hosting emits as an
/// undefined symbol -- so a global is bound at the definition site, not at every use.
/// Living here (a library module, elaborated once) avoids that, and the names read the
/// same at every call site.
use canopy_paint {Color}

/// Opaque red.
pub def red : Color := Color.rgb 255i64 0i64 0i64

/// Opaque green.
pub def green : Color := Color.rgb 0i64 255i64 0i64

/// Opaque blue.
pub def blue : Color := Color.rgb 0i64 0i64 255i64

/// Opaque black.
pub def black : Color := Color.black

/// Opaque white.
pub def white : Color := Color.white
