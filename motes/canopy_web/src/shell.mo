/// The browser translation layer: a `web_event::WebEvent` into a
/// `canopy::Event`, and a `canopy_raster::Canvas` into `<canvas>` pixels.
///
/// The counterpart of `canopy_desktop/src/shell.mo`, and the same shape on
/// purpose: everything here is a pure function or a thin `IO` wrapper, so what
/// can go wrong is a mapping. The two backends share the element tree, the
/// router, the theme and the rasterizer; only the platform boundary differs,
/// which is the whole reason `canopy` does not know a window exists.
///
/// ## No key translation table
///
/// `canopy::keys` speaks the browser's own key names (`KeyboardEvent.key`:
/// `"ArrowLeft"`, `"Backspace"`, `"a"`), which is what `web_event::WebEvent.key`
/// already carries, so a keystroke maps across unchanged. That decision was
/// taken in Phase 6 with this half in mind; the desktop shell is the one that
/// needed a table (`sdl3`'s key names are SDL's).
///
/// ## The clipboard is real events here
///
/// A browser fires `copy`/`cut`/`paste`, so a shell does not have to read a
/// chord table the way the SDL half does: the event IS the operation. The
/// `canopy` half is unchanged -- routing still answers with the text on
/// `Routed.clipboard`, and the loop writes it back.
use init::view {View, View.clone}
use canopy::types {FontId, Modifiers, MouseButton, Primitive}
use canopy_layout {Point, Rect, Size}
use canopy_paint {Color}
use canopy::types {Event}
use canopy_raster {
    Canvas, Canvas.buffer, Canvas.clear, Canvas.height, Canvas.width, State, draw_with,
}
use canopy_text {Font}
use web_wasm::canvas {Canvas.buffer_size, Canvas.fit, Canvas.put_rgba}
use web_wasm::types {Node}
use web_event::event {WebEvent}
use web_wasm::event {WebEvent.prevent_default}

// ═══ Events ═══

/// A surface coordinate as a `canopy_layout::Point`.
///
/// A named def rather than an inline literal: a bare struct literal in an
/// argument position miscompiles self-hosted, which is the trap `canopy_desktop`'s
/// `at` exists for too.
pub def at (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

/// Whether a bit is set in a browser event's modifier bitmask.
pub def has_mod (e : WebEvent) (bit : I64) : Bool :=
    Bool.not (I64.beq (I64.and e.modifiers bit) 0i64)

/// The `canopy::Modifiers` a browser event carries, decoded from its bitmask
/// (`shift = 1, ctrl = 2, alt = 4, meta = 8`).
///
/// `logo` is `meta`, which is Cmd on macOS and Super elsewhere -- exactly what
/// `Modifiers.primary` means, so the browser's own "primary shortcut" convention
/// lands with no per-platform branch. `ctrl` is kept SEPARATE and is not folded
/// into `primary`: a page that binds Ctrl-C to something of its own must not have
/// it stolen as a copy, and the browser tells the two bits apart precisely so an
/// app can.
pub def modifiers_of (e : WebEvent) : Modifiers :=
    let m : Modifiers := {
        shift := has_mod e 1i64,
        ctrl := has_mod e 2i64,
        alt := has_mod e 4i64,
        logo := has_mod e 8i64,
    } in m

/// The `canopy::MouseButton` a `MouseEvent.button` number names
/// (`0` left, `1` middle, `2` right).
pub def button_of (n : I64) : MouseButton :=
    if I64.beq n 1i64
    then MouseButton.middle
    else if I64.beq n 2i64
    then MouseButton.right
    else MouseButton.left

/// A size in logical units.
pub def size_of (w : F64) (h : F64) : Size :=
    let s : Size := { width := w, height := h } in s

/// One browser event as a `canopy::Event`, or `Option.none` for one the
/// framework has no use for.
///
/// The `kind` string is the DOM's event type, which is what `web_event` keeps.
/// A pointer event is treated as a mouse one: Canopy has no pressure or
/// pointer-id concept yet, and a browser reports a mouse as a pointer, so
/// `pointerdown` is a `mouse_down`.
///
/// `paste`'s text rides on the event's `data` (`DataTransfer.getData("text/plain")`,
/// which `web_event` already reads), and an empty paste answers
/// `Event.paste ""` -- the router treats that as "insert nothing", which is the
/// same no-op every other platform's empty clipboard paste is.
pub def to_canopy (e : WebEvent) : Option Event :=
    if Bool.not e.valid
    then Option.none
    else to_canopy_kind e

/// The arm table, split out so `to_canopy` is one guard plus one call.
pub def to_canopy_kind (e : WebEvent) : Option Event :=
    let k : String := e.kind in
    if String.beq k "pointerdown" || String.beq k "mousedown"
    then Option.some (Event.mouse_down (button_of e.button) (at e.client_x e.client_y))
    else if String.beq k "pointerup" || String.beq k "mouseup"
    then Option.some (Event.mouse_up (button_of e.button) (at e.client_x e.client_y))
    else if String.beq k "pointermove" || String.beq k "mousemove"
    then Option.some (Event.cursor_moved (at e.client_x e.client_y))
    else if String.beq k "wheel"
    then Option.some (Event.wheel e.delta_x e.delta_y)
    else if String.beq k "keydown"
    then Option.some (Event.key_down e.key (modifiers_of e) e.repeat)
    else if String.beq k "keyup"
    then Option.some (Event.key_up e.key (modifiers_of e))
    else if String.beq k "compositionend"
    then Option.some (Event.text_input e.data)
    else if String.beq k "copy"
    then Option.some Event.copy
    else if String.beq k "cut"
    then Option.some Event.cut
    else if String.beq k "paste"
    then Option.some (Event.paste e.data)
    else Option.none

/// The clipboard text a routed copy/cut should put on the system clipboard.
///
/// The browser's own `copy` event carries an `event.clipboardData` the page may
/// write into while the event is still in flight -- so unlike SDL, no async
/// clipboard handle is needed, and unlike the desktop half there is no
/// `set_clipboard` round trip. This returns the text the loop should write, and
/// the loop calls `write_clipboard`.
pub def clipboard_of (text : String) : String := text

/// Stop the browser's default action for the event in flight.
///
/// Called for an event a widget CLAIMED: Tab would otherwise move the browser's
/// focus, and Backspace would navigate back. That is the consequence the desktop
/// half's `Routed.handled` never has, and it is the whole reason a browser backend
/// needs the flag at all.
///
/// A wrapper rather than a re-export, so `web_loop` imports one name from this mote
/// instead of reaching into `web_wasm`, and so a future browser that wants a
/// different default policy has one place to change.
pub def prevent_default (u : Unit) : IO Unit :=
    let _ : Unit := u in
    WebEvent.prevent_default

// ═══ Frames ═══

/// Put `c`'s pixels on the DOM canvas `node` and report whether they landed.
///
/// The canvas's drawing buffer must equal the canvas exactly, because
/// `putImageData` ignores the context transform -- `fit_canvas` is what makes
/// them agree, and a mismatch reports `false` rather than drawing a clipped or
/// stale frame.
pub def present (node : Node) (c : Canvas) : IO Bool :=
    Shared.with_view (Canvas.buffer c) (fn v => Canvas.put_rgba node (View.clone v) (Canvas.width c) (Canvas.height c))

/// Resize the DOM canvas's drawing buffer to its layout size times the device
/// pixel ratio, and report the new pixel extent.
///
/// A browser canvas has two sizes: the CSS box the page lays out, and the pixel
/// buffer the drawing goes into. A Retina-class display wants the second to be
/// the first times `devicePixelRatio`, or the frame is drawn at half resolution
/// and scaled up blurry. `Canvas.fit` is that operation; this only reports the
/// result in the `I64` the rasterizer wants.
pub def fit_canvas (node : Node) : IO (Pair I64 I64) := do {
    let _ <- Canvas.fit node;
    let size <- Canvas.buffer_size node;
    match size {
        Pair.pair w h => IO.pure (Pair.pair (F64.to_i64 w) (F64.to_i64 h)),
    }
}

/// A layout area of `w` x `h` logical units at the origin.
pub def area_of (w : I64) (h : I64) : Rect :=
    let r : Rect := {
        x := 0.0, y := 0.0, width := I64.to_f64 w, height := I64.to_f64 h,
    } in r

// ═══ Painting ═══

/// Clear `c` to `background`, then draw `prims` with `font` registered under
/// `fid`, so a `text_run` renders real glyphs instead of placeholder boxes.
pub def paint_font (c : Canvas) (prims : List Primitive) (background : Color)
    (fid : FontId) (font : Font) : IO Unit := do {
    Canvas.clear c background;
    let st : State := State.with_font (State.start c) fid font;
    draw_with c prims st
}
