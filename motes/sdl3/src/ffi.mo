/// The SDL3 C API, bound by name at link time.
///
/// Handles are `Ptr`. `String` crosses as `char*` (the `SSL_set1_host`
/// convention `motes/tls/src/ffi.mo` established), so a window title and a
/// clipboard string pass directly.
///
/// ## Effect typing
///
/// Every call that mutates state or does I/O is declared `RawIO A`; the
/// `.mo` wrappers in `window.mo` add the `IO.mk` layer. Pure getters keep
/// their raw type. `SDL_GetError` is the interesting case: it READS
/// thread-local state, which is an observable outside the program, but SDL
/// only touches it from the calling thread and the wrapper calls it
/// immediately after a failure -- declaring it `RawIO` would make every
/// error path two lines instead of one for no gain. It is declared bare and
/// documented as such.
///
/// ## The `Bool` return
///
/// SDL returns C `bool`, which the FFI maps to `i1` and the codegen
/// materializes as a real Monad `Bool` (`codegen/src/emit.mo`'s
/// `materialize_extern_bool`). That path had a bug until this mote was
/// written: the `i1` was widened to a bare 0/1 word with no constructor, so
/// the first consumer read address 0 or 1 as a tag header and segfaulted.
/// `SDL_Init` is the repro; the fix and its test are in that file.
///
/// ## `void` returns
///
/// SDL's `void` functions (`SDL_DestroyWindow`, `SDL_Quit`) are declared
/// `RawIO Unit`. The FFI has no `void` ABI, so the declaration is `i64` and
/// the wrapper's return cast is the constant 0 -- which is what the
/// `emit_extern_return_cast` `void` arm does.
///
/// Integer literals: there is no `U64` literal form and no `I32.add` here,
/// so combined flags are one conversion of a precomputed value
/// (`motes/sqlite/src/ffi.mo`'s convention).

// ─── lifecycle ───────────────────────────────────────────────────────

#[extern "c"]
def SDL_Init (flags : U32) : RawIO Bool

#[extern "c"]
def SDL_Quit : RawIO Unit

#[extern "c"]
def SDL_GetError : Ptr

// ─── version ─────────────────────────────────────────────────────────

#[extern "c"]
def SDL_GetVersion : I32

/// Discard SDL's current error.
///
/// Needed because SDL's error is ONE thread-local slot, rewritten by the last failing
/// call: a wrapper that checks a pointer's validity out of band
/// (`SDL_GetTextureSize`, `SDL_GetWindowFlags`) must clear the slot BEFORE the creation
/// call, or a real failure gets reported as whatever the validity check wrote.
#[extern "c"]
def SDL_ClearError : RawIO Unit

/// `SDL_VERSIONNUM_MAJOR` on a packed version word.
///
/// Widened to `I64` first and masked there: `I32` has no `and` in `init`
/// (only `I32.beq`/`gt`), and a version word is a small positive number so
/// the widening is exact.
pub def version_major (v : I32) : I64 :=
    I64.div (I64.and (I32.to_i64 v) 0x00FF0000i64) 65536i64

/// `SDL_VERSIONNUM_MINOR`.
pub def version_minor (v : I32) : I64 :=
    I64.div (I64.and (I32.to_i64 v) 0x0000FF00i64) 256i64

/// `SDL_VERSIONNUM_MICRO`.
pub def version_micro (v : I32) : I64 :=
    I64.and (I32.to_i64 v) 0x000000FFi64

/// The version this binding was written against: SDL3 3.4's ABI.
///
/// `SDL_GetVersion` reports the version of the LOADED library, which is what
/// the struct offsets in `event.mo` actually depend on. A mismatch is not
/// fatal -- SDL 3.x keeps the event layout -- but an SDL 4 would be, and a
/// silent mis-decode is exactly the failure mode an ABI pin exists to make
/// loud. `Window.open` refuses a library whose major version is not 3.
pub def expected_major : I64 := 3

// ─── window ──────────────────────────────────────────────────────────

#[extern "c"]
def SDL_CreateWindow (title : String) (w : I32) (h : I32) (flags : U64) : RawIO Ptr

#[extern "c"]
def SDL_DestroyWindow (w : Ptr) : RawIO Unit

#[extern "c"]
def SDL_GetWindowSize (w : Ptr) (out_w : Ptr) (out_h : Ptr) : RawIO Bool

#[extern "c"]
def SDL_SetWindowTitle (w : Ptr) (title : String) : RawIO Unit

#[extern "c"]
def SDL_GetWindowPixelDensity (w : Ptr) : F32

/// The window's SDL id -- the same value `SdlEvent.window_of_event` reports, so a loop
/// can match an event to the window it came from. `Uint32` in SDL; answer `U32` so the
/// comparison is against the id's own width.
#[extern "c"]
def SDL_GetWindowID (w : Ptr) : U32

#[extern "c"]
def SDL_GetWindowFlags (w : Ptr) : U64

#[extern "c"]
def SDL_GetTextureSize (t : Ptr) (out_w : Ptr) (out_h : Ptr) : RawIO Bool

#[extern "c"]
def SDL_ShowWindow (w : Ptr) : RawIO Bool

// ─── renderer ────────────────────────────────────────────────────────

#[extern "c"]
def SDL_CreateRenderer (w : Ptr) (name : Ptr) : RawIO Ptr

#[extern "c"]
def SDL_DestroyRenderer (r : Ptr) : RawIO Unit

#[extern "c"]
def SDL_GetRendererName (r : Ptr) : Ptr

#[extern "c"]
def SDL_SetRenderDrawColor (r : Ptr) (red : U8) (green : U8) (blue : U8) (alpha : U8) : RawIO Bool

#[extern "c"]
def SDL_RenderClear (r : Ptr) : RawIO Bool

#[extern "c"]
def SDL_RenderPresent (r : Ptr) : RawIO Bool

#[extern "c"]
def SDL_RenderReadPixels (r : Ptr) (rect : Ptr) : RawIO Ptr

#[extern "c"]
def SDL_RenderTexture (r : Ptr) (tex : Ptr) (src : Ptr) (dst : Ptr) : RawIO Bool

// ─── texture ─────────────────────────────────────────────────────────

#[extern "c"]
def SDL_CreateTexture (r : Ptr) (format : U32) (access : I32) (w : I32) (h : I32) : RawIO Ptr

#[extern "c"]
def SDL_DestroyTexture (t : Ptr) : RawIO Unit

#[extern "c"]
def SDL_UpdateTexture (t : Ptr) (rect : Ptr) (pixels : Ptr) (pitch : I32) : RawIO Bool

// ─── surfaces (pixel readback for the gate) ──────────────────────────

#[extern "c"]
def SDL_ReadSurfacePixel (s : Ptr) (x : I32) (y : I32) (r : Ptr) (g : Ptr) (b : Ptr) (a : Ptr) : RawIO Bool

#[extern "c"]
def SDL_DestroySurface (s : Ptr) : RawIO Unit

// ─── events ──────────────────────────────────────────────────────────

#[extern "c"]
def SDL_PollEvent (event_out : Ptr) : RawIO Bool

#[extern "c"]
def SDL_WaitEventTimeout (event_out : Ptr) (timeout_ms : I32) : RawIO Bool

#[extern "c"]
def SDL_FlushEvents (lo : U32) (hi : U32) : RawIO Unit

// ─── clock ───────────────────────────────────────────────────────────

#[extern "c"]
def SDL_GetTicks : U64

#[extern "c"]
def SDL_Delay (ms : U32) : RawIO Unit

// ─── clipboard ───────────────────────────────────────────────────────

#[extern "c"]
def SDL_SetClipboardText (text : String) : RawIO Bool

#[extern "c"]
def SDL_GetClipboardText : Ptr

// ─── text input / IME ────────────────────────────────────────────────

#[extern "c"]
def SDL_StartTextInput (w : Ptr) : RawIO Bool

#[extern "c"]
def SDL_StopTextInput (w : Ptr) : RawIO Bool

// ─── the constants a caller names ────────────────────────────────────

/// `SDL_INIT_VIDEO`: the `SDL_InitFlags` bit for the video subsystem.
pub def video_flag : U32 := 0x00000020u32

/// `SDL_PIXELFORMAT_ABGR8888` -- `SDL_DEFINE_PIXELFORMAT(PACKED32, RGBA,
/// 8888, 32, 4)`. This is SDL's name for "four bytes per pixel, R G B A in
/// memory on a little-endian host", which is exactly the layout
/// `canopy_raster`'s frame buffer uses, so the upload is a straight copy
/// with no per-pixel swizzle.
pub def pixel_format_abgr8888 : U32 := 0x16762004u32

/// `SDL_TEXTUREACCESS_STREAMING`: the texture is rewritten every frame.
pub def texture_access_streaming : I32 := 1i32

/// `SDL_WINDOW_RESIZABLE`.
pub def window_resizable : U64 := 0x0000000000000020u64

/// `SDL_WINDOW_HIGH_PIXEL_DENSITY`.
pub def window_high_dpi : U64 := 0x0000000000002000u64

/// `SDL_BUTTON_LEFT` / `_MIDDLE` / `_RIGHT`, which is the numbering
/// `event.mo`'s `mouse_button` reports.
pub def button_left : I64 := 1
pub def button_middle : I64 := 2
pub def button_right : I64 := 3
