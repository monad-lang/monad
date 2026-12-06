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
/// ## Logical versus pixel extent
///
/// A window has TWO sizes and confusing them is a whole class of bug:
///
///   * the **logical** size (points) is what a layout pass works in, and what
///     `Window.width`/`Window.height` answer;
///   * the **pixel** size is the logical size times the display's density,
///     and it is what the streaming texture and `canopy_raster`'s `Canvas`
///     must BOTH be sized to.
///
/// `Window.pixel_extent` is the one conversion between them, and every
/// allocation below is expressed through it. The texture used to be created
/// at the LOGICAL size while the shell's canvas was allocated at the PIXEL
/// size: on a density-1 display that is invisible, and on a Retina-class
/// display `SDL_UpdateTexture` reads a pitch wider than the texture's own
/// row, so the frame lands cropped and sheared. One formula, one bug.
///
/// ## Resizing
///
/// `Window.resize` rebuilds the texture and answers a `Window` carrying the
/// new logical extent. SDL3 has no resize call for a streaming texture, so
/// the old one is destroyed and a new one created at the new pixel size: a
/// stale texture clips a shrinking window and letterboxes a growing one.
/// The extent is carried in the value rather than re-queried per frame so
/// that the layout pass and the canvas it draws into are always the same
/// size; a query that disagreed with the canvas would put every rect in the
/// wrong place for one frame.
///
/// ## Reading the frame back
///
/// `read_pixel` goes `SDL_RenderReadPixels` (`SDL_Surface*`) ->
/// `SDL_ReadSurfacePixel` -> `SDL_DestroySurface`. Under
/// `SDL_VIDEO_DRIVER=offscreen` that round trip returns the presented
/// frame, verified on this machine against the offscreen driver's `opengl`
/// renderer -- which is what lets the gate compare real pixels with no
/// display, no screenshot tool and no compositor.
use lib::event {decode, window_of, SdlEvent}
use lib::ffi {
    button_left, button_middle, button_right, expected_major,
    pixel_format_abgr8888, texture_access_streaming, version_major, version_micro,
    version_minor, SDL_ClearError, SDL_CreateRenderer, SDL_CreateTexture,
    SDL_CreateWindow,
    SDL_Delay, SDL_DestroyRenderer, SDL_DestroySurface, SDL_DestroyTexture,
    SDL_DestroyWindow, SDL_FlushEvents, SDL_GetClipboardText, SDL_GetError,
    SDL_GetRendererName, SDL_GetTextureSize, SDL_GetTicks, SDL_GetVersion, SDL_GetWindowFlags,
    SDL_GetWindowPixelDensity, SDL_GetWindowSize, SDL_Init, SDL_PollEvent, SDL_Quit,
    SDL_RenderClear,
    SDL_RenderPresent, SDL_RenderReadPixels, SDL_RenderTexture, SDL_ReadSurfacePixel,
    SDL_SetClipboardText, SDL_SetRenderDrawColor, SDL_SetWindowTitle, SDL_StartTextInput,
    SDL_StopTextInput,
    SDL_GetWindowID, SDL_UpdateTexture, SDL_WaitEventTimeout, video_flag, window_resizable,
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
///
/// `width`/`height` are the LOGICAL extent, kept here rather than queried
/// per frame so the layout pass and the canvas cannot disagree about the
/// window's size (see the header's "Logical versus pixel extent"). The
/// display's density is read on demand -- it is a property of the monitor,
/// not of the window -- so this can drift if a window is dragged to a
/// monitor of another density, which `resize` re-reads and corrects.
pub struct Window {
    handle : Ptr,
    renderer : Ptr,
    texture : Ptr,
    width : I64,
    height : I64,
}

pub def Window.width (w : Window) : I64 := w.width
pub def Window.height (w : Window) : I64 := w.height

/// The window's logical size as `(width, height)`.
pub def Window.size (w : Window) : Pair I64 I64 :=
    Pair.pair w.width w.height

/// The window's PIXEL size, `(width, height)`: the logical extent times the
/// display density, never below 1. This is the size a frame buffer and the
/// streaming texture both need.
pub def Window.pixel_extent (w : Window) : Pair I64 I64 :=
    // `F64.lt` is private to `init`, so "below 1.0" is spelled as the negation
    // of `gt` -- the same clamp convention `canopy_paint`'s colour code uses.
    let d : F64 := Window.pixel_density w in
    let s : F64 := if F64.gt 1.0 d then 1.0 else d in
    let pw : I64 := F64.to_i64 (I64.to_f64 w.width * s) in
    let ph : I64 := F64.to_i64 (I64.to_f64 w.height * s) in
    Pair.pair pw ph

/// The window's current logical size as SDL reports it, `(width, height)`.
///
/// A read rather than a field: after a resize event, SDL and this value must
/// be asked the same question or a frame lands at the old size. `size` is
/// the stored answer and this is the live one; `resize` is what makes them
/// agree.
pub def Window.size_now (w : Window) : IO (Pair I64 I64) := do {
    let cw <- ByteBuf.alloc 4i64;
    let ch <- ByteBuf.alloc 4i64;
    let _ <- IO.mk (SDL_GetWindowSize w.handle (ByteBuf.ptr cw) (ByteBuf.ptr ch));
    let cwv <- int_cell cw;
    let chv <- int_cell ch;
    IO.pure (Pair.pair cwv chv)
}

/// The little-endian `I32` a four-byte scratch cell holds.
def int_cell (b : ByteBuf) : IO I64 := do {
    let xs <- ByteBuf.to_list b 4i64;
    IO.pure (int_of_bytes xs)
}

/// The `I32` the first four bytes of `xs` hold, sign-extended.
def int_of_bytes (xs : List U8) : I64 :=
    let raw : I64 :=
        byte_or xs 0i64
            + (byte_or xs 1i64 * 256i64)
            + (byte_or xs 2i64 * 65536i64)
            + (byte_or xs 3i64 * 16777216i64) in
    if I64.lt raw 2147483648i64 then raw else raw - 4294967296i64

/// `xs`'s byte at `i`, or 0 past the end.
def byte_or (xs : List U8) (i : I64) : I64 :=
    match List.get i xs {
        Option.some b => U8.to_i64 b,
        Option.none => 0i64,
    }

/// Create a `width` x `height` logical-unit window with a renderer and a
/// streaming frame texture.
///
/// Resizable, so a shell can follow a user's resize without reopening. The
/// texture is allocated at the PIXEL extent (`Window.pixel_extent`), because
/// `upload` hands it a canvas of that size.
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

/// The window's own renderer, and the streaming texture at its pixel extent.
///
/// ## Why the error is cleared first
///
/// SDL keeps ONE thread-local error string and the last failing call rewrites it. This
/// module detects failure out of band -- a `Ptr` is opaque and cannot be null-tested -- by
/// asking `SDL_GetTextureSize`, which on a null texture SETS the error to
/// "Parameter 'texture' is invalid". So the previous code reported that string for a
/// window that failed for an entirely different reason: the real message was overwritten
/// by the validity CHECK before anyone could read it.
///
/// Clearing before the creation call fixes the ORDER, which is the bug. It only helps
/// while `SDL_CreateTexture` itself sets an error, though, and a null RENDERER leaves the
/// slot empty -- so a zero extent is caught before the call, and an empty slot after it
/// gets a message that names the likely cause (`no_texture_error`).
pub def open_renderer (win : Ptr) (width : I64) (height : I64)
    : IO (Result SdlError Window) := do {
    let pw : I64 := pixel_dim width win;
    let ph : I64 := pixel_dim height win;
    if zero_extent pw ph
    then bad_size width height pw ph
    else open_renderer_sized win width height pw ph
}

/// Whether either pixel extent is below one, which no texture can occupy.
pub def zero_extent (w : I64) (h : I64) : Bool :=
    Bool.or (I64.lt w 1i64) (I64.lt h 1i64)

/// A diagnostic that names the numbers SDL cannot see: the window's LOGICAL size and the
/// PIXEL extent derived from it. This is the extent that rounded to zero.
def bad_size (width : I64) (height : I64) (pw : I64) (ph : I64)
    : IO (Result SdlError a) := do {
    let px : String := concat3 (I64.to_string pw) "x" (I64.to_string ph);
    let logical : String := concat3 (I64.to_string width) "x" (I64.to_string height);
    let size : String := concat3 logical "-unit window (" (String.concat px " pixels)");
    let line : String := String.concat "cannot create a frame texture for a " size;
    IO.pure (Result.err (SdlError.mk line))
}

/// Three strings joined, as one def.
///
/// `String.concat` takes exactly TWO arguments, so `String.concat a b c` parses as
/// `(String.concat a b) c` -- applying a `String` to an argument, which the interpreter
/// catches and the compiled backend turns into a call through a garbage closure. That
/// crash is what this def exists to avoid, and it is why the chains above are written
/// out rather than chained three deep.
def concat3 (a : String) (b : String) (c : String) : String :=
    String.concat a (String.concat b c)

def open_renderer_sized (win : Ptr) (width : I64) (height : I64) (pw : I64) (ph : I64)
    : IO (Result SdlError Window) := do {
    let _ <- IO.mk SDL_ClearError;
    let ren <- IO.mk (SDL_CreateRenderer win Ptr.null);
    let tex <- IO.mk (SDL_CreateTexture ren pixel_format_abgr8888
        texture_access_streaming (I64.to_i32 pw) (I64.to_i32 ph));
    open_finish win ren tex width height
}

/// One logical dimension as pixels, for a window whose density is read from
/// `win`. The `Ptr` form of `Window.pixel_extent`, for the create path,
/// which has no `Window` value yet.
def pixel_dim (logical : I64) (win : Ptr) : I64 :=
    let d : F64 := F32.to_f64 (SDL_GetWindowPixelDensity win) in
    let s : F64 := if F64.gt 1.0 d then 1.0 else d in
    F64.to_i64 (I64.to_f64 logical * s)

def open_finish (win : Ptr) (ren : Ptr) (tex : Ptr) (width : I64) (height : I64) : IO (Result SdlError Window) := do {
    let ok <- texture_created tex;
    match ok {
        false => no_texture_error unit,
        true => do {
            IO.pure (Result.ok { handle := win, renderer := ren, texture := tex,
                width := width, height := height })
        },
    }
}

/// `w` resized to `width` x `height` LOGICAL units: the streaming texture is
/// recreated at the new pixel extent and the returned `Window` carries the
/// new logical size.
///
/// The old texture is destroyed first, because SDL has no "resize texture"
/// operation: a texture is a fixed allocation, and `SDL_UpdateTexture`
/// silently clips what does not fit. A shrinking window would then draw the
/// top-left corner of an old frame and a growing one would leave a band
/// untouched -- which is exactly the bug this call exists to fix.
pub def Window.resize (w : Window) (width : I64) (height : I64)
    : IO (Result SdlError Window) := do {
    let wlog : I64 := if I64.lt width 1i64 then 1i64 else width;
    let hlog : I64 := if I64.lt height 1i64 then 1i64 else height;
    let pw : I64 := pixel_dim wlog w.handle;
    let ph : I64 := pixel_dim hlog w.handle;
    if zero_extent pw ph
    then bad_size wlog hlog pw ph
    else resize_sized w wlog hlog pw ph
}

/// The resize's second half: recreate the texture at the new pixel extent.
///
/// The old texture is destroyed FIRST, so a failure leaves the window without one -- which
/// is why the error has to name the new size rather than falling back silently.
def resize_sized (w : Window) (wlog : I64) (hlog : I64) (pw : I64) (ph : I64)
    : IO (Result SdlError Window) := do {
    let _ <- IO.mk (SDL_DestroyTexture w.texture);
    let _ <- IO.mk SDL_ClearError;
    let tex <- IO.mk (SDL_CreateTexture w.renderer pixel_format_abgr8888
        texture_access_streaming (I64.to_i32 pw) (I64.to_i32 ph));
    let ok <- texture_created tex;
    if ok
    then resize_ok w tex wlog hlog
    else no_texture_error unit
}

/// SDL's own message for a texture that came back null, or a stated one when the slot is
/// EMPTY.
///
/// The empty case is real: `SDL_CreateTexture` can return NULL without setting an error,
/// and a renderer that was never created (`SDL_CreateRenderer` answered NULL, which this
/// module cannot see) is the usual reason. "SDL gave no reason" is a poor report; naming
/// the likely cause is what turns a support question into a diagnosis.
def no_texture_error (u : Unit) : IO (Result SdlError a) := do {
    let _ : Unit := u;
    let msg <- CString.read SDL_GetError;
    if String.is_empty msg
    then no_renderer_error unit
    else IO.pure (Result.err (SdlError.mk msg))
}

def no_renderer_error (u : Unit) : IO (Result SdlError a) := do {
    let _ : Unit := u;
    let why : String := "SDL_CreateTexture returned NULL and SDL set no error --"
        ++ " SDL_CreateRenderer most likely failed (no GPU, driver or display)";
    IO.pure (Result.err (SdlError.mk why))
}

/// The answer of a successful `Window.resize`.
def resize_ok (w : Window) (tex : Ptr) (width : I64) (height : I64)
    : IO (Result SdlError Window) :=
    IO.pure (Result.ok { handle := w.handle, renderer := w.renderer, texture := tex,
        width := width, height := height })

/// Close the window: texture, renderer, window -- SDL requires the
/// dependents first.
pub def Window.close (w : Window) : IO Unit := do {
    let _ <- IO.mk (SDL_DestroyTexture w.texture);
    let _ <- IO.mk (SDL_DestroyRenderer w.renderer);
    let _ <- IO.mk (SDL_DestroyWindow w.handle);
    IO.pure unit
}

/// Retitle the window.
/// The window's SDL id, which is what an `SdlEvent` names.
///
/// The join between an event and the window it came from: `SDL_GetWindowID` and the
/// `windowID` inside `SDL_Event` are the same namespace, so a loop owning several
/// windows compares this against `SdlEvent.window_of_event`.
pub def Window.id (w : Window) : I64 :=
    U32.to_i64 (SDL_GetWindowID w.handle)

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

/// Upload only the rectangle `src` of `pixels`: `src` is in PIXELS (the same
/// units as `pitch` and the canvas), and the row stride is unchanged, so
/// this is one `SDL_UpdateTexture` with a rectangle rather than a whole
/// surface.
///
/// This is the call that makes a damage list worth computing: a hover that
/// lights one 40x20 button copies those 800 pixels instead of the whole
/// frame. The rectangle is clamped to the texture's own extent by SDL, and a
/// rect with no area updates nothing, so a caller does not have to test for
/// that.
pub def upload_rect (w : Window) (pixels : Buf U8) (src : RectI) (pitch : I64) : IO Bool := do {
    let scratch <- ByteBuf.alloc 16i64;
    let _ <- put_rect scratch src;
    let ok <- Buf.with_ptr pixels (fn (p : Ptr) =>
        IO.mk (SDL_UpdateTexture w.texture (ByteBuf.ptr scratch) p (I64.to_i32 pitch)));
    let _ <- ByteBuf.free scratch;
    IO.pure ok
}

/// An integer rectangle in PIXELS: what `SDL_UpdateTexture` and
/// `SDL_RenderReadPixels` both want, and what `canopy_layout`'s `Rect` is
/// not (that one is `F64` and in logical units).
pub struct RectI {
    x : I64,
    y : I64,
    w : I64,
    h : I64,
}

/// An integer rectangle.
pub def RectI.of (x : I64) (y : I64) (w : I64) (h : I64) : RectI :=
    let r : RectI := { x := x, y := y, w := w, h := h } in r

pub def RectI.x (r : RectI) : I64 := r.x
pub def RectI.y (r : RectI) : I64 := r.y
pub def RectI.w (r : RectI) : I64 := r.w
pub def RectI.h (r : RectI) : I64 := r.h

/// Whether the rectangle covers no pixels.
pub def RectI.is_empty (r : RectI) : Bool :=
    Bool.or (I64.lt r.w 1i64) (I64.lt r.h 1i64)

/// Write `r` into a 16-byte `SDL_Rect` scratch cell: `x, y, w, h`, each a
/// little-endian `Sint32`.
///
/// The scratch is filled byte by byte through `ByteBuf.of_list` then
/// `copy_into`, because the FFI has no "write an integer at an address"
/// helper and inventing one for four fields would be a wider hole than this
/// file already has. Four bytes per field, sign-extended through two's
/// complement so a negative offset (a rect dragged off the left edge) is
/// written as the `Sint32` SDL expects rather than as a huge positive one.
def put_rect (cell : ByteBuf) (r : RectI) : IO Unit := do {
    let bytes : List U8 :=
        List.append (s32_bytes r.x) (List.append (s32_bytes r.y)
            (List.append (s32_bytes r.w) (s32_bytes r.h)));
    let src <- ByteBuf.of_list bytes;
    let _ <- ByteBuf.copy_into cell 0i64 src;
    IO.pure unit
}

/// `v` as four little-endian bytes, wrapped from two's complement.
def s32_bytes (v : I64) : List U8 :=
    let u : I64 := if I64.lt v 0i64 then I64.add v 4294967296i64 else v in
    List.cons (U32.to_u8 (I64.to_u32 (I64.and u 255i64)))
        (List.cons (U32.to_u8 (I64.to_u32 (I64.and (I64.div u 256i64) 255i64)))
            (List.cons (U32.to_u8 (I64.to_u32 (I64.and (I64.div u 65536i64) 255i64)))
                (List.cons (U32.to_u8 (I64.to_u32 (I64.and (I64.div u 16777216i64) 255i64)))
                    List.empty)))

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
    IO.pure (Option.some (SdlEvent.text_input (window_of bs) text))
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
