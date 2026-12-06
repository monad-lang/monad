// `canopy_web`'s library root -- bare `use canopy_web` resolves here.
//
// The browser backend: `shell` is the translation (a `web_event::WebEvent` into
// a `canopy::Event`, a `Canvas` into `<canvas>` pixels, a fit to the device
// pixel ratio) and `web_loop` is the loop that drives a `Program` against them.
//
// The pure half -- the element tree, the router, the theme, the rasterizer -- is
// the SAME code the desktop backend uses. That is the claim this mote exists to
// demonstrate: a Canopy app is written once and its only backend-specific part is
// the entry point that calls `run`.
pub use lib::shell {
    at, modifiers_of, button_of, size_of,
    to_canopy, to_canopy_kind, clipboard_of, prevent_default,
    present, fit_canvas, area_of, paint_font,
}

pub use lib::a11y_dom {mirror_of, publish, Open, Open.depth, Open.el}

pub use lib::web_loop {
    WebProgram, WebProgram.start, WebProgram.update, WebProgram.draw,
    WebProgram.on_start, WebProgram.images,
    web_program_of, web_program_with_start, web_program_with_images,
    WebSession, WebSession.model, WebSession.widgets, WebSession.focused,
    WebSession.pointer, WebSession.timers, WebSession.with_timers, WebSession.with_state,
    WebSession.next_seq, web_session_start, web_session_at, WebTimer, WebTimer.due_at, WebTimer.seq,
    WebTimer.msg,
    WebTurn, WebTurn.session, WebTurn.stop, WebTurn.fired,
    web_apply_msg, web_run_command, web_run_batch, web_run_start, web_queue_timer,
    web_due_timer, web_drop_timer, web_earliest, web_wait_ms,
    WebOutcome, WebOutcome.frames, WebOutcome.why,
    frame_prims, paint_view, run_web, step_web, tick_web, web_time_is_up,
    WebHost, WebHost.node, WebHost.canvas, WebHost.metrics, WebHost.theme,
    WebHost.background, WebHost.scale, WebHost.font, WebHost.has_font,
    web_host_of, web_present, background_of,
}
