/// The font the probe draws with: `canopy_text`'s bundled Nunito subset.
///
/// A module of its own rather than a `use ... as` alias, because an alias
/// renames a TYPE but not a TERM -- `use canopy_text {font as ui_font}` makes
/// `ui_font` unusable as a value (`ui_font is not imported`). One def here is
/// the cheapest way to give it a name that reads well at the call site.
use canopy_text {Font, font}

/// The bundled UI face, parsed.
pub def the_font (u : Unit) : Font := font unit
