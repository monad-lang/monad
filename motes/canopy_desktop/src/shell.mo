/// The translation layer: SDL's events into `canopy::Event`, and a
/// `Primitive` list into pixels on a window.
///
/// Everything here is a pure function or a thin `IO` wrapper, so the SHAPE is
/// readable and the only thing that can go wrong is a mapping -- which is what
/// a windowed example's golden pixels check.
///
/// ## Two event types, two names
///
/// `sdl3::SdlEvent` is the binding's vocabulary and `canopy::types::Event` is
/// the platform-agnostic one, and a shell has to name both in one file. That
/// is why `sdl3`'s type is `SdlEvent` rather than `Event`: a `use ... as`
/// alias renames a type but NOT its constructors, so two types called `Event`
/// in one module would make every constructor pattern need a qualified
/// spelling, which the parser does not accept in a `match`.
use init::view {View, View.clone}
use canopy::headless {Frame, layout_frame}
use canopy {Drawn, Drawn.prim}
use canopy::keys {chord_copy, chord_cut, chord_paste, shortcut_of}
use canopy::types {Element, Event, FontId, Modifiers, MouseButton, Primitive}
use canopy_layout {Point, Rect, Size, TextMetrics}
use canopy_paint {Color, ColorBytes}
use canopy_raster {
    Canvas, Canvas.buffer, Canvas.clear, Canvas.width, ImageStore, MaskEntry, ShapedRun,
    State, damage_rects, draw_state, draw_with,
}

// `canopy_raster::lib`'s re-export list carries `decode` and `Rgba`-shaped names too,
// and importing a name from two `use` lines in one module breaks elaboration in the
// self-hosted compiler -- the reported error lands in an unrelated def (`pixel_is`,
// `sdl3::read_surface_pixel`) rather than at the import. Everything named above comes
// from ONE `use`; `chord_*`/`shortcut_of` come from `canopy::keys` and are distinct.
use sdl3 {
    SdlEvent, Window, Window.pixel_density, button_left, button_middle, button_right,
    get_clipboard, has_mod, mod_alt, mod_ctrl, mod_gui, mod_shift, present, read_pixel,
    Rgba, set_clipboard, upload,
}
use canopy_text {Font}
use std::buf {Buf}

// ═══ Events ═══

/// The `canopy::MouseButton` an SDL button number names.
///
/// SDL numbers its buttons 1 = left, 2 = middle, 3 = right; the extra buttons
/// on a five-button mouse are 4..8 and map to left, so an extra button still
/// clicks rather than doing nothing.
pub def button_of (n : I64) : MouseButton :=
    if I64.beq n button_middle
    then MouseButton.middle
    else if I64.beq n button_right
    then MouseButton.right
    else MouseButton.left

/// The `canopy::Modifiers` an SDL modifier bit set carries.
///
/// `logo` is Cmd on macOS and the Windows/Super key elsewhere, which is what
/// `canopy::Modifiers.primary` tests for a platform's primary shortcut.
pub def modifiers_of (mods : I64) : Modifiers :=
    { shift := has_mod mods mod_shift,
        ctrl := has_mod mods mod_ctrl,
        alt := has_mod mods mod_alt,
        logo := has_mod mods mod_gui }

/// A pointer position as a `canopy_layout::Point`.
///
/// A named def rather than an inline literal: a bare struct literal in an
/// argument position miscompiles self-hosted (AGENTS.md's gotcha list), and
/// this one is used four times.
pub def at (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

/// A size in logical units.
pub def size_of (width : I64) (height : I64) : Size :=
    let s : Size := { width := I64.to_f64 width, height := I64.to_f64 height } in s

/// Logical units to a pixel on this display, never below 1.
///
/// Canopy lays out in logical units and the rasterizer works in pixels, so a
/// Retina-class display asks for a texture twice the size rather than a
/// blurry one.
pub def scale_of (w : Window) : F64 :=
    let d : F64 := Window.pixel_density w in
    if d < 1.0 then 1.0 else d

/// One SDL event as a `canopy::Event`.
///
/// `quit` becomes `close_requested`, which is the loop's exit condition.
/// `resized` carries the new logical size, because a layout pass needs it and
/// the scale is a property of the display rather than of the event.
pub def to_canopy (w : Window) (ev : SdlEvent) : Option Event :=
    // The window each variant names is BOUND and DISCARDED (`_window`): `canopy::Event` is
    // deliberately window-agnostic -- a widget does not care which window it is in -- and
    // the multi-window loop has already demultiplexed by id before calling this
    // (`multi.mo`'s `deliver`). Binding it rather than eliding the field keeps every
    // pattern's arity honest, which is what a missed field breaks.
    match ev {
        SdlEvent.mouse_moved _window x y =>
            let p : Point := at x y in
            Option.some (Event.cursor_moved p),
        SdlEvent.mouse_button _window b down x y =>
            let p : Point := at x y in
            let btn : MouseButton := button_of b in
            if down
            then Option.some (Event.mouse_down btn p)
            else Option.some (Event.mouse_up btn p),
        SdlEvent.wheel _window dx dy =>
            Option.some (Event.wheel dx dy),
        SdlEvent.key _window key down rep mods =>
            let m : Modifiers := modifiers_of mods in
            if down
            then Option.some (Event.key_down key m rep)
            else Option.some (Event.key_up key m),
        SdlEvent.text_input _window text =>
            Option.some (Event.text_input text),
        SdlEvent.resized _window width height =>
            let sz : Size := size_of width height in
            let d : F64 := scale_of w in
            Option.some (Event.resized sz d),
        SdlEvent.quit _window =>
            Option.some Event.close_requested,
    }

/// The clipboard `Event` a primary-modified keystroke means, if any.
///
/// SDL reports `Cmd/Ctrl-C` as an ordinary `key_down` whose key NAME already carries
/// the modifier's effect (`SDL_KMOD_GUI` on macOS turns the keydown into text input,
/// and the name SDL reports is the letter), so the shell has to look at the modifiers
/// itself. `canopy::keys::shortcut_of` owns the chord table -- this is only the
/// `IO` half: a PASTE needs the clipboard's text, which is a platform read, and a
/// copy or a cut needs nothing.
///
/// A paste with an empty clipboard answers `Event.paste ""`, which the router treats
/// as "insert nothing" rather than as an error: pasting from an empty clipboard is a
/// no-op everywhere else, and reporting it as a failure would need an error channel
/// this type does not have.
pub def clipboard_event (key : String) (mods : Modifiers) : IO (Option Event) :=
    match shortcut_of key mods {
        Option.none => IO.pure Option.none,
        Option.some chord =>
            if String.beq chord chord_copy
            then IO.pure (Option.some Event.copy)
            else if String.beq chord chord_cut
            then IO.pure (Option.some Event.cut)
            else paste_now unit,
    }

def paste_now (u : Unit) : IO (Option Event) := do {
    let text <- get_clipboard u;
    IO.pure (Option.some (Event.paste text))
}

/// Put a routed event's clipboard text on the system clipboard, if there is any.
///
/// `Routed.clipboard` is `""` for "nothing to copy", so an empty answer is skipped:
/// writing `""` would wipe the user's clipboard every time a stray Cmd-C landed on a
/// field with no selection.
pub def copy_to_clipboard (text : String) : IO Unit :=
    if String.is_empty text
    then IO.pure Unit.unit
    else do {
        let _ <- set_clipboard text;
        IO.pure Unit.unit
    }

// ═══ Frames ═══

/// What one frame produced: the display list and the rects it damaged.
///
/// There is no canvas field: the canvas belongs to the shell and is reused
/// frame to frame, which is the point of a damage list.
pub struct Painted {
    prims : List Primitive,
    damage : List Rect,
}

pub def Painted.prims (p : Painted) : List Primitive := p.prims
pub def Painted.damage (p : Painted) : List Rect := p.damage

/// Lay `view` out in `area` and report the display list plus its damage.
///
/// This is `canopy`'s headless pipeline (`layout_frame` -> `Frame.prims`) with
/// `canopy_raster`'s `damage_rects` on top: the same tree the headless tests
/// assert a display list for is what the window draws.
pub def frame_of (m : TextMetrics) (view : Element Msg) (area : Rect) : Painted :=
    let f : Frame Msg := layout_frame m view area in
    let drawn : List Drawn := Frame.prims f in
    let prims : List Primitive := prims_of_drawn drawn in
    let damaged : List Rect := damage_rects prims State.empty in
    let p : Painted := { prims := prims, damage := damaged } in p

/// The primitives of a display list, dropping the bounds each carries.
///
/// `Frame.prims` answers `List Drawn` (`render.mo`'s `bounds` + `prim` pairs),
/// which is what routing needs and what the rasterizer does not: `draw_with`
/// takes `List Primitive` and clips against its own state. Keeping the two
/// apart is why `Painted` carries `prims` alone -- a `Drawn` read as a
/// `Primitive` dereferences the wrong field and segfaults, which is exactly
/// what this def exists to prevent.
#[terminating]
def prims_of_drawn (ds : List Drawn) : List Primitive :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (Drawn.prim d) (prims_of_drawn rest),
    }

/// Clear `c` to `background`, then draw `prims` through the rasterizer.
///
/// No font is registered, so a `text_run` draws `canopy_raster`'s placeholder
/// boxes. That is the right default for a caller with no face to give -- and
/// the wrong one for a real app, which wants `paint_font`.
pub def paint (c : Canvas) (prims : List Primitive) (background : Color) : IO Unit := do {
    Canvas.clear c background;
    draw_with c prims (State.start c)
}

/// Clear `c` to `background`, then draw `prims` with `font` registered under
/// `fid` -- so a `text_run` whose `Primitive` names that id renders real
/// glyphs instead of placeholder boxes.
///
/// This is the seam Phase 3's placeholder was waiting for: `canopy_text`
/// parses the bundled face (`canopy_text::bundled`), and this hands the result
/// to `canopy_raster`, which measures it with the same `TextMetrics` the
/// layout used. A mismatch between the two would show as glyphs that overlap
/// or leave gaps, which is what the windowed example's pixel probes are for.
pub def paint_images (c : Canvas) (prims : List Primitive) (images : ImageStore)
    (background : Color) : IO Unit := do {
    Canvas.clear c background;
    let st : State := State.with_images (State.start c) images;
    draw_with c prims st
}

pub def paint_font (c : Canvas) (prims : List Primitive) (background : Color)
    (fid : FontId) (font : Font) : IO Unit := do {
    Canvas.clear c background;
    let st : State := State.with_font (State.start c) fid font;
    draw_with c prims st
}

/// Paint with BOTH a font and the image store registered.
///
/// The widget loop needs both at once: its view draws real glyphs (a `text_run`
/// whose `FontId` has no registered face renders as placeholder boxes) and may
/// draw pictures. One combined entry point is what makes it impossible to
/// register one of the two and forget the other -- which is exactly how the
/// widget example came to draw a page of grey boxes.
pub def paint_font_images (c : Canvas) (prims : List Primitive) (images : ImageStore)
    (background : Color) (fid : FontId) (font : Font) : IO Unit := do {
    Canvas.clear c background;
    let st : State := State.with_font (State.with_images (State.start c) images) fid font;
    draw_with c prims st
}

/// Clear `c` and draw `prims` with no font registered, carrying `cache` across
/// calls. The fontless form of `paint_font_images_cached`, for a caller that
/// renders shapes and placeholder boxes rather than text.
pub def paint_cached (c : Canvas) (prims : List Primitive) (background : Color)
    (cache : List MaskEntry) : IO (List MaskEntry) := do {
    Canvas.clear c background;
    let end <- draw_state c prims (State.start_with c cache);
    IO.pure (State.cache end)
}

/// Paint with a font, an image store, AND the glyph masks the last frame built --
/// answering the masks this frame built for the next one.
///
/// This is the loop's entry point. `State.start` begins with an empty glyph cache,
/// so the plain `paint_font_images` re-rasterizes every glyph of every text run on
/// every frame: a window redrawing sixty times a second did the same two dozen
/// outline rasterizations sixty times over, for a byte-identical mask each time.
/// Threading the cache across frames removes that without changing a single pixel
/// -- the mask is a function of `(font, gid, px)` alone, because the pen position
/// is applied at blit time.
pub def paint_font_images_cached (c : Canvas) (prims : List Primitive)
    (images : ImageStore) (cache : List MaskEntry) (shaped : List ShapedRun)
    (background : Color) (fid : FontId) (font : Font) : IO Caches := do {
    Canvas.clear c background;
    let st : State := State.with_font
        (State.with_images (State.start_cached c cache shaped) images) fid font;
    let end <- draw_state c prims st;
    IO.pure { masks := State.cache end, shaped := State.shaped end }
}

/// The two renderer caches a frame builds, carried from one frame to the next.
///
/// Both are keyed by what the frame asked for rather than by where it drew: a mask
/// is `(font, gid, px)` and a shaping is `(font, px, text)`, and neither depends on
/// the pen position. So reusing them across frames cannot change a pixel -- the
/// snapshot gate is what proves it.
pub struct Caches {
    masks : List MaskEntry,
    shaped : List ShapedRun,
}

pub def Caches.masks (c : Caches) : List MaskEntry := c.masks

pub def Caches.shaped (c : Caches) : List ShapedRun := c.shaped

/// No caches yet: what a first frame starts from.
pub def Caches.empty : Caches :=
    let c : Caches := { masks := List.empty, shaped := List.empty } in c

// ═══ Geometry ═══

/// The full-window layout area, in logical units.
///
/// Here rather than in `desktop.mo` because both loops need it (the widget loop lays
/// a frame out per event), and a private def in one module is not reachable from the
/// other.
pub def area_of (w : Window) : Rect :=
    let r : Rect := {
        x := 0.0, y := 0.0,
        width := I64.to_f64 (Window.width w), height := I64.to_f64 (Window.height w),
    } in r

// ═══ Geometry ═══

/// The frame buffer's pixel size for a logical size on this display: logical times
/// the display scale, so a Retina-class display gets a bigger buffer rather than a
/// blurry one.
pub def pixels_of (logical : I64) (w : Window) : I64 :=
    let d : F64 := Window.pixel_density w in
    let s : F64 := if d < 1.0 then 1.0 else d in
    F64.to_i64 (I64.to_f64 logical * s)

// ═══ Pixel readback ═══

/// One pixel of the presented frame.
pub def pixel (w : Window) (x : I64) (y : I64) : IO Rgba :=
    read_pixel w x y

/// Whether a presented pixel is `col`, ignoring alpha.
///
/// The alpha is ignored on purpose: the canvas is cleared to an opaque
/// background, so comparing it would test SDL's blend state rather than what
/// was drawn.
pub def pixel_is (w : Window) (x : I64) (y : I64) (col : Color) : IO Bool := do {
    let px <- read_pixel w x y;
    let want : ColorBytes := Color.to_bytes col;
    IO.pure (I64.beq px.r (U8.to_i64 want.r)
        && I64.beq px.g (U8.to_i64 want.g)
        && I64.beq px.b (U8.to_i64 want.b))
}

// ═══ Presenting ═══

/// Upload the whole canvas into the frame texture.
///
/// `Canvas` holds `width * height * 4` `U8`s in row-major R G B A order, which
/// is `SDL_PIXELFORMAT_ABGR8888` on a little-endian host -- so this is one
/// copy with no per-pixel work.
pub def blit (w : Window) (c : Canvas) : IO Bool := do {
    let pitch : I64 := I64.mul (Canvas.width c) 4i64;
    // `upload` takes the owned buffer; the canvas's handle is read out of its
    // `Shared` cell for the call (SDL_UpdateTexture copies, so the payload only
    // has to outlive the call).
    Shared.with_view (Canvas.buffer c) (fn v => upload w (View.clone v) pitch)
}

/// Upload and present in one call -- the ordinary frame.
pub def show (w : Window) (c : Canvas) : IO Bool := do {
    let _ <- blit w c;
    present w
}
