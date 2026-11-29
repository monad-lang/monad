/// The window, renderer and texture: what a shell drives.
///
/// Everything here wraps `lib::ffi`'s raw externs in `IO` and hides the
/// `Ptr`s, so `canopy_desktop` never spells a C symbol.
///
/// ## Failure, and why there is no `Ptr` null test
///
/// `SDL_CreateWindow` and friends report failure by returning `NULL`, and
/// Monad's `Ptr` is opaque on purpose: it cannot be compared, printed or
/// cast to an integer, so a null check is not expressible. SDL offers one
/// honest substitute -- `SDL_GetWindowFlags` returns 0 for a null window
/// and a non-zero flag word for a live one -- and every `open` step goes
/// through it (`window_created`, `texture_created`). That is a real check
/// rather than a simulated one; it is spelled once here so no caller has to
/// know the trick.
///
/// ## The present path
///
/// One streaming `ABGR8888` texture, `SDL_RenderTexture` +
/// `SDL_RenderPresent`. That format is byte-for-byte `canopy_raster`'s
/// frame buffer on a little-endian host (R G B A per pixel, row-major), so
/// `upload` is one `Buf.with_ptr` into `SDL_UpdateTexture` with no
/// per-pixel work. Measuring it is what found `std`'s `Buf.data_ptr` bug: it
/// declared its parameter `Shared (Buf E)`, so the native was handed the
/// `Shared.of` box instead of the buffer and returned a NULL payload
/// address. `SDL_UpdateTexture` answered "Parameter 'pixels' is invalid",
/// which is the exact string that narrowed it.
///
/// ## Reading the frame back
///
/// `read_pixel` goes `SDL_RenderReadPixels` (`SDL_Surface*`) ->
/// `SDL_ReadSurfacePixel` -> `SDL_DestroySurface`. Under
/// `SDL_VIDEO_DRIVER=offscreen` that round trip returns the presented
/// frame, verified on this machine against the offscreen driver's `opengl`
/// renderer -- which is what lets the gate compare real pixels with no
/// display, no screenshot tool and no compositor.
use lib::event {decode, SdlEvent}
use lib::ffi {
    button_left, button_middle, button_right, expected_major,
    pixel_format_abgr8888, texture_access_streaming, version_major, version_micro,
    version_minor, SDL_CreateRenderer, SDL_CreateTexture, SDL_CreateWindow,
    SDL_Delay, SDL_DestroyRenderer, SDL_DestroySurface, SDL_DestroyTexture,
    SDL_DestroyWindow, SDL_FlushEvents, SDL_GetClipboardText, SDL_GetError,
    SDL_GetRendererName, SDL_GetTextureSize, SDL_GetTicks, SDL_GetVersion, SDL_GetWindowFlags,
    SDL_GetWindowPixelDensity, SDL_Init, SDL_PollEvent, SDL_Quit, SDL_RenderClear,
    SDL_RenderPresent, SDL_RenderReadPixels, SDL_RenderTexture, SDL_ReadSurfacePixel,
    SDL_SetClipboardText, SDL_SetRenderDrawColor, SDL_SetWindowTitle, SDL_StartTextInput,
    SDL_StopTextInput,
    SDL_UpdateTexture, SDL_WaitEventTimeout, video_flag, window_resizable,
}
use std::buf {Buf}
use std::bytebuf {ByteBuf}
use std::cstring {CString.read}

// ─── errors ──────────────────────────────────────────────────────────

/// SDL's own message. SDL's diagnostics are good and specific, and a
/// taxonomy invented over 200 failure reasons would be a lie about how
/// useful they are.
pub struct SdlError {
    message : String,
}

pub def SdlError.message (e : SdlError) : String := e.message

/// SDL's current error string, copied into a Monad `String`.
pub def last_error (u : Unit) : IO String := CString.read SDL_GetError

/// A `Result SdlError a` carrying SDL's current message.
def failed (u : Unit) : IO (Result SdlError a) := do {
    let msg <- CString.read SDL_GetError;
    IO.pure (Result.err (SdlError.mk msg))
}

// ─── the library ─────────────────────────────────────────────────────

/// What `SDL_Init` said, and which version answered.
pub struct Init {
    ok : Bool,
    major : I64,
    minor : I64,
    micro : I64,
}

pub def Init.ok (i : Init) : Bool := i.ok
pub def Init.major (i : Init) : I64 := i.major
pub def Init.minor (i : Init) : I64 := i.minor
pub def Init.micro (i : Init) : I64 := i.micro

/// `"3.4.12"`, for a diagnostic line.
pub def Init.version_string (i : Init) : String :=
    String.concat (I64.to_string i.major)
        (String.concat "." (String.concat (I64.to_string i.minor)
            (String.concat "." (I64.to_string i.micro))))

/// Bring SDL's video subsystem up and report the loaded library's version.
pub def init (u : Unit) : IO Init := do {
    let ok <- IO.mk (SDL_Init video_flag);
    let v := SDL_GetVersion;
    IO.pure { ok := ok, major := version_major v, minor := version_minor v, micro := version_micro v }
}

/// Tear the library down. A program that exits without this is fine (SDL
/// installs an `atexit` handler), but the windowed gate calls it so the
/// process ends cleanly.
pub def close (u : Unit) : IO Unit := IO.mk SDL_Quit

/// Whether the loaded library is the major version `event.mo`'s byte
/// offsets were written against. SDL 3.x keeps the `SDL_Event` layout; an
/// SDL 4 would not, and a silent mis-decode is the failure this makes loud.
pub def version_ok (i : Init) : Bool :=
    I64.beq i.major expected_major

// ─── a window ────────────────────────────────────────────────────────

/// A window, its renderer and its frame texture.
pub struct Window {
    handle : Ptr,
    renderer : Ptr,
    texture : Ptr,
    width : I64,
    height : I64,
}

pub def Window.width (w : Window) : I64 := w.width
pub def Window.height (w : Window) : I64 := w.height

/// The window's size as `(width, height)`.
pub def Window.size (w : Window) : Pair I64 I64 :=
    Pair.pair w.width w.height

/// Create a `width` x `height` logical-unit window with a renderer and a
/// streaming frame texture.
///
/// Resizable, so a shell can follow a user's resize without reopening.
/// `pixel_density` reports the display scale, which the shell applies to
/// this logical size to get the texture's pixel size.
pub def Window.create (title : String) (width : I64) (height : I64) : IO (Result SdlError Window) := do {
    let flags : U64 := window_resizable;
    let win <- IO.mk (SDL_CreateWindow title (I64.to_i32 width) (I64.to_i32 height) flags);
    match window_created win {
        false => failed unit,
        true => open_renderer win width height,
    }
}

/// Whether `w` names a real window. `SDL_GetWindowFlags` returns 0 for
/// `NULL` and a non-zero flag word for a live window -- the only
/// pointer-validity test SDL's API offers, and the reason this file does
/// not need to compare `Ptr`s.
def window_created (w : Ptr) : Bool :=
    Bool.not (I64.beq (U64.to_i64 (SDL_GetWindowFlags w)) 0i64)

/// Whether `t` names a real texture. `SDL_GetTextureSize` succeeds only for
/// a live texture, which makes it the texture-side equivalent of
/// `window_created`. The out-parameters are scratch cells whose contents
/// are not read: the return value is the whole answer.
def texture_created (t : Ptr) : IO Bool := do {
    let cw <- ByteBuf.alloc 4i64;
    let ch <- ByteBuf.alloc 4i64;
    let ok <- IO.mk (SDL_GetTextureSize t (ByteBuf.ptr cw) (ByteBuf.ptr ch));
    IO.pure ok
}

def open_renderer (win : Ptr) (width : I64) (height : I64) : IO (Result SdlError Window) := do {
    let ren <- IO.mk (SDL_CreateRenderer win Ptr.null);
    let tex <- IO.mk (SDL_CreateTexture ren pixel_format_abgr8888
        texture_access_streaming (I64.to_i32 width) (I64.to_i32 height));
    open_finish win ren tex width height
}

def open_finish (win : Ptr) (ren : Ptr) (tex : Ptr) (width : I64) (height : I64) : IO (Result SdlError Window) := do {
    let ok <- texture_created tex;
    match ok {
        false => failed unit,
        true => do {
            IO.pure (Result.ok { handle := win, renderer := ren, texture := tex,
                width := width, height := height })
        },
    }
}

/// Close the window: texture, renderer, window -- SDL requires the
/// dependents first.
pub def Window.close (w : Window) : IO Unit := do {
    let _ <- IO.mk (SDL_DestroyTexture w.texture);
    let _ <- IO.mk (SDL_DestroyRenderer w.renderer);
    let _ <- IO.mk (SDL_DestroyWindow w.handle);
    IO.pure unit
}

/// Retitle the window.
pub def Window.set_title (w : Window) (title : String) : IO Unit :=
    IO.mk (SDL_SetWindowTitle w.handle title)

/// The display's pixel density: 1.0 normally, 2.0 on a Retina-class
/// display.
pub def Window.pixel_density (w : Window) : F64 :=
    F32.to_f64 (SDL_GetWindowPixelDensity w.handle)

/// Which renderer SDL picked -- "opengl", "software", "metal". Worth
/// printing at startup: which one you got explains a frame rate.
pub def Window.renderer_name (w : Window) : IO String :=
    CString.read (SDL_GetRendererName w.renderer)

// ─── presenting ──────────────────────────────────────────────────────

/// Upload `pixels` (an `ABGR8888` `Buf U8`, `width * height * 4` bytes,
/// row-major) into the frame texture, with `pitch` as the row stride in
/// bytes.
///
/// `SDL_UpdateTexture` copies, so the buffer only has to outlive the call,
/// which is exactly the scope `Buf.with_ptr` gives it.
pub def upload (w : Window) (pixels : Buf U8) (pitch : I64) : IO Bool :=
    Buf.with_ptr pixels (fn (p : Ptr) => IO.mk (SDL_UpdateTexture w.texture Ptr.null p (I64.to_i32 pitch)))

/// Draw the texture over the whole window and present.
///
/// The clear comes first: the texture is opaque, but a window resize can
/// otherwise show the previous frame's edge for one frame.
pub def present (w : Window) : IO Bool := do {
    let _ <- IO.mk (SDL_SetRenderDrawColor w.renderer 0u8 0u8 0u8 255u8);
    let _ <- IO.mk (SDL_RenderClear w.renderer);
    let drawn <- IO.mk (SDL_RenderTexture w.renderer w.texture Ptr.null Ptr.null);
    let shown <- IO.mk (SDL_RenderPresent w.renderer);
    IO.pure (drawn && shown)
}

// ─── reading the frame back ──────────────────────────────────────────

/// One pixel of the presented frame.
pub struct Rgba { r : I64, g : I64, b : I64, a : I64 }

/// Read the pixel at `(x, y)` out of the currently presented frame.
pub def read_pixel (w : Window) (x : I64) (y : I64) : IO Rgba := do {
    let surf <- IO.mk (SDL_RenderReadPixels w.renderer Ptr.null);
    let px <- read_surface_pixel surf x y;
    let _ <- IO.mk (SDL_DestroySurface surf);
    IO.pure px
}

def read_surface_pixel (surf : Ptr) (x : I64) (y : I64) : IO Rgba := do {
    let cr <- ByteBuf.alloc 4i64;
    let cg <- ByteBuf.alloc 4i64;
    let cb <- ByteBuf.alloc 4i64;
    let ca <- ByteBuf.alloc 4i64;
    let _ <- IO.mk (SDL_ReadSurfacePixel surf (I64.to_i32 x) (I64.to_i32 y)
        (ByteBuf.ptr cr) (ByteBuf.ptr cg) (ByteBuf.ptr cb) (ByteBuf.ptr ca));
    let r <- first_byte cr;
    let g <- first_byte cg;
    let b <- first_byte cb;
    let a <- first_byte ca;
    IO.pure { r := r, g := g, b := b, a := a }
}

/// The first byte of a cell, as `I64`; `-1` for an empty buffer, which the
/// four-byte allocs above never are.
def first_byte (b : ByteBuf) : IO I64 := do {
    let s := Shared.of b;
    let xs <- ByteBuf.to_list (Shared.get s) 1i64;
    IO.pure (first_of xs)
}

def first_of (xs : List U8) : I64 :=
    match xs {
        List.empty => (-1i64),
        List.cons hd tl => U8.to_i64 hd,
    }

// ─── events ──────────────────────────────────────────────────────────

/// Poll one event; `none` when the queue is empty.
///
/// One 128-byte scratch buffer per call rather than one held in `Window`:
/// SDL writes into it and returns immediately, so keeping it would widen a
/// mutable handle's lifetime for nothing.
pub def poll (u : Unit) : IO (Option SdlEvent) := do {
    let buf <- ByteBuf.alloc 128i64;
    let s := Shared.of buf;
    let got <- IO.mk (SDL_PollEvent (ByteBuf.ptr (Shared.get s)));
    decode_from got (Shared.get s)
}

/// Wait up to `timeout_ms` for one event. `0` returns at once and a
/// negative value blocks -- `SDL_WaitEventTimeout`'s own convention,
/// passed through rather than re-spelled.
pub def wait (timeout_ms : I64) : IO (Option SdlEvent) := do {
    let buf <- ByteBuf.alloc 128i64;
    let s := Shared.of buf;
    let got <- IO.mk (SDL_WaitEventTimeout (ByteBuf.ptr (Shared.get s)) (I64.to_i32 timeout_ms));
    decode_from got (Shared.get s)
}

/// Read the buffer back out and decode it, or report "nothing happened".
def decode_from (got : Bool) (buf : ByteBuf) : IO (Option SdlEvent) :=
    match got {
        false => IO.pure Option.none,
        true => decode_buf buf,
    }

def decode_buf (buf : ByteBuf) : IO (Option SdlEvent) := do {
    let bs <- ByteBuf.to_list (Shared.get (Shared.of buf)) 128i64;
    match decode bs {
        Option.some ev => IO.pure (Option.some ev),
        Option.none =>
            // `decode` cannot follow the `const char *text` field, so the TEXT
            // event is completed here, where the pointer can be copied.
            if is_text_input_tag bs then decode_text_io bs else IO.pure Option.none,
    }
}

/// SDL_EVENT_TEXT_INPUT's tag, 0x303, little-endian in the first two bytes.
def is_text_input_tag (bs : List U8) : Bool :=
    I64.beq (list_byte bs 0i64) 3i64 && I64.beq (list_byte bs 1i64) 3i64

def list_byte (bs : List U8) (i : I64) : I64 :=
    match List.get i bs {
        Option.some b => U8.to_i64 b,
        Option.none => 0i64,
    }

/// Copy the eight pointer bytes at offset 24 into a `ByteBuf`, take the pointer,
/// and read SDL's NUL-terminated string out of it.
def decode_text_io (bs : List U8) : IO (Option SdlEvent) := do {
    let ptr_bytes : List U8 := bytes_from bs 24i64 8i64;
    let pb <- ByteBuf.of_list ptr_bytes;
    let text <- CString.read (ByteBuf.take_ptr pb);
    let _ <- ByteBuf.free pb;
    IO.pure (Option.some (SdlEvent.text_input text))
}

#[terminating]
def bytes_from (bs : List U8) (start : I64) (n : I64) : List U8 :=
    if I64.lt n 1i64
    then List.empty
    else
        List.cons (match List.get start bs { Option.some b => b, Option.none => 0u8 })
            (bytes_from bs (I64.add start 1i64) (I64.sub n 1i64))

/// Drop everything SDL has queued, without decoding it.
pub def flush_events (u : Unit) : IO Unit :=
    IO.mk (SDL_FlushEvents 0u32 0x0000FFFFu32)

// ─── the clock ───────────────────────────────────────────────────────

/// Milliseconds since SDL started, for a frame budget.
pub def ticks (u : Unit) : I64 :=
    U64.to_i64 (SDL_GetTicks)

/// Sleep `ms` milliseconds.
pub def delay (ms : I64) : IO Unit :=
    IO.mk (SDL_Delay (I64.to_u32 ms))

// ─── the clipboard ───────────────────────────────────────────────────

/// Copy `text` to the system clipboard.
pub def set_clipboard (text : String) : IO Bool :=
    IO.mk (SDL_SetClipboardText text)

/// The system clipboard's text, copied out of SDL's own string.
pub def get_clipboard (u : Unit) : IO String :=
    CString.read SDL_GetClipboardText

// ─── text input / IME ────────────────────────────────────────────────

/// Tell SDL a text field has focus, so it starts delivering committed text
/// (and, on platforms with an IME, shows the composition UI). SDL 3 takes the
/// window whose input state is changing, and answers whether it succeeded.
pub def start_text_input (w : Window) : IO Bool := IO.mk (SDL_StartTextInput w.handle)

/// Tell SDL no text field has focus in `w`.
pub def stop_text_input (w : Window) : IO Bool := IO.mk (SDL_StopTextInput w.handle)

// ─── the button numbering ────────────────────────────────────────────

/// SDL's button number as `canopy::MouseButton`'s constructor name.
///
/// SDL numbers them 1 = left, 2 = middle, 3 = right; a five-button mouse
/// adds 4..8, which this maps to left so an extra button still clicks
/// rather than silently doing nothing.
pub def button_name (n : I64) : String :=
    if I64.beq n button_middle then "middle"
    else if I64.beq n button_right then "right"
    else "left"

/// Whether `n` is one of the three buttons Canopy models.
pub def known_button (n : I64) : Bool :=
    I64.beq n button_left || I64.beq n button_middle || I64.beq n button_right
