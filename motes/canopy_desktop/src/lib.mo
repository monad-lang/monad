// `canopy_desktop`'s library root -- bare `use canopy_desktop` resolves here.
//
// Two modules: `shell` is the translation (an SDL event -> `canopy::Event`, a
// `Primitive` list -> pixels on a window) and `desktop` is the loop. The split
// is what lets the translation be read -- and, once a headless shell exists,
// tested -- without opening a window.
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
    Probe, Probe.at, Probe.ink_in, Probe.what, Where, Where.at, Where.box,
    ProbeResult, ProbeResult.samples,
    Sampled, Sampled.what, Sampled.ok,
    all_ok, failures, describe, describe_one, draw_once, summarise, Summary,
    Summary.ok, Summary.bad, Summary.lines, Sampled, canvas_width,
}

pub use lib::probe_font {the_font}
