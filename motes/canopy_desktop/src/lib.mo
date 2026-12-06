// `canopy_desktop`'s library root -- bare `use canopy_desktop` resolves here.
//
// Three modules: `shell` is the translation (an SDL event -> `canopy::Event`,
// a display list -> pixels on a window), `desktop` is the loop, and `probe` is
// the gate's readback. `probe_font` names the bundled face so a call site reads
// `the_font unit` rather than `canopy_text::font`.
pub use lib::shell {
    Painted, Painted.prims, Painted.damage,
    at, size_of, scale_of, button_of, modifiers_of, to_canopy, area_of, pixels_of,
    clipboard_event, copy_to_clipboard,
    frame_of, paint, paint_cached, paint_font, paint_images, paint_font_images,
    paint_font_images_cached, Caches, Caches.empty, Caches.masks, Caches.shaped,
    pixel, pixel_is, blit, show,
}

pub use lib::desktop {
    Outcome, Outcome.frames, Outcome.stopped_by, Outcome.summary,
    Shell, Shell.model, Shell.focused, Shell.canvas,
    run,
}

// Multi-window: a registry of open windows drained from one event stream, each event
// routed by the window id it carries. Separate from `desktop.run` so the single-window
// loop every gate exercises stays exactly the loop it was.
//
// `Registry` is NOT re-exported: it is a plain `List (Live S)` (see `multi.mo`'s note
// on why there is no bespoke inductive), so the only declarations carrying that prefix
// are the two projections below. Naming `Registry` itself in a `use` names something no
// file declares, and the loader rejects it -- which this line did until Phase 21's
// cross-mote check caught it, with the multi-window gate still green because that gate
// builds a FIXTURE rather than the mote's own `lib.mo`.
pub use lib::multi {
    Live, Live.window, Live.model, Live.focused, Live.frames, Live.advance,
    Registry.count, Registry.frames, run_multi,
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

// The widget-aware loop: runtime widget state, themed painting, focus and `Command`.
//
// `run` above is the counter gate's loop. `widget_loop::run` is the one a widget app
// uses: it carries a `WidgetStates` beside the model, routes through
// `canopy::event::dispatch` (so hover, drag, wheel and keys work), paints through
// `canopy_theme::themed`, and interprets `Command.after` with a deadline queue.
pub use lib::widget_loop {
    Program, Program.start, Program.draw, Program.update, Program.on_start, Program.images,
    Program.font,
    program_of, program_with_images,
    Session, Session.model, Session.widgets, Session.focused, Session.pointer,
    Session.timers, Session.with_timers, session_start,
    Timer, Timer.due_at, Timer.msg, Timer.seq,
    Turn, Turn.session, Turn.stop, Turn.fired, program_with_start,
    apply_msg, run_command, run_batch, queue_timer,
    due_timer, drop_timer, earliest, wait_ms,
    frame_prims, WidgetOutcome, WidgetOutcome.frames, WidgetOutcome.why, run_widgets,
    program_with_keys, program_with_images_keys, Program.on_key,
    time_is_up,
}
