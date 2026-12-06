// monad-sdl3 -- the SDL3 binding.
//
// Re-export hub (bare `use sdl3` resolves here). A consumer gets the event
// vocabulary, the version guard, and the window/renderer/texture surface;
// the raw `SDL_*` externs stay package-private except for the named
// constants, because nothing above this mote should spell a C symbol.
pub use lib::event {
    SdlEvent, decode, is_close, type_of,
    byte_at, uint_at, int_at, uint16_at, f32_at, bool_at,
    key_name_of, key_table, has_mod,
    tag_quit, tag_window_resized, tag_window_pixel_size, tag_window_close,
    tag_key_down, tag_text_input,
    tag_mouse_motion, tag_mouse_down, tag_mouse_up, tag_mouse_wheel,
    mod_shift, mod_ctrl, mod_alt, mod_gui,
}

pub use lib::ffi {
    version_major, version_minor, version_micro, expected_major,
    video_flag, pixel_format_abgr8888, texture_access_streaming,
    window_resizable, window_high_dpi,
    button_left, button_middle, button_right,
}

pub use lib::window {
    SdlError, SdlError.message, last_error,
    Init, Init.ok, Init.major, Init.minor, Init.micro, Init.version_string,
    init, close, version_ok,
    Window, Window.width, Window.height, Window.size, Window.size_now, Window.id,
    Window.pixel_extent, Window.create, Window.close, Window.resize,
    Window.set_title, Window.pixel_density, Window.renderer_name,
    RectI, RectI.of, RectI.x, RectI.y, RectI.w, RectI.h, RectI.is_empty,
    upload, upload_rect, present,
    Rgba, read_pixel,
    poll, wait, flush_events,
    ticks, delay,
    set_clipboard, get_clipboard, start_text_input, stop_text_input,
    button_name, known_button,
}
