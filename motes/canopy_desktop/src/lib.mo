// `canopy_desktop`'s library root -- bare `use canopy_desktop` resolves here.
//
// Three modules: `shell` is the translation (an SDL event -> `canopy::Event`,
// a display list -> pixels on a window), `desktop` is the loop, and `probe` is
// the gate's readback. `probe_font` names the bundled face so a call site reads
// `the_font unit` rather than `canopy_text::font`.
pub use lib::shell {
    Painted, Painted.prims, Painted.damage,
    at, size_of, scale_of, button_of, modifiers_of, to_canopy,
    frame_of, paint, paint_font, pixel, pixel_is, blit, show,
}

pub use lib::desktop {
    Outcome, Outcome.frames, Outcome.stopped_by, Outcome.summary,
    Shell, Shell.model, Shell.focused, Shell.canvas,
    run,
}

pub use lib::probe {
    Once, Once.make, Setup, Setup.title, Setup.width, Setup.height, Setup.metrics,
    Setup.background,
    Where, Where.at, Where.box, Where.point_at, Where.rect_at, Where.x, Where.y,
    Where.width, Where.height,
    Probe, Probe.at, Probe.ink_in, Probe.what,
    ProbeResult, ProbeResult.samples,
    Sampled, Sampled.what, Sampled.ok, Sampled.line,
    Summary, Summary.ok, Summary.bad, Summary.lines, summarise,
    draw_once, display_of, canvas_width,
}

pub use lib::probe_font {the_font}
