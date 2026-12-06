/// The HarfBuzz C API, bound by name at link time.
///
/// Handles are `Ptr`. This cannot pass a struct by value or hand Monad a struct
/// from C (`plans/implementations/c-rust-ffi.md`), so -- exactly as
/// `motes/sdl3/src/event.mo` does with `SDL_Event` -- the arrays HarfBuzz
/// returns are read as BYTES at fixed offsets, and `shape.mo` does that
/// decoding. The layouts are pinned there, with the `offsetof` output that
/// established them.
///
/// ## Effect typing
///
/// Every call that mutates state, writes memory or an out-parameter, or does I/O
/// is `RawIO A`; `shape.mo`'s wrappers add the `IO.mk` layer. The pure getters
/// keep their bare return type:
///
///   * `hb_version_string` reads a compiled-in constant.
///   * `hb_face_get_upem` and `hb_face_get_glyph_count` read an immutable face
///     table that was parsed when the face was created.
///
/// `hb_blob_get_length` is `RawIO` rather than bare: it borrows a `hb_blob_t`
/// whose contents were DUPLICATED from Monad-owned memory at creation, and the
/// call is what turns that ownership transfer into an observable number.
///
/// ## Why `hb_blob_create` carries the font bytes
///
/// Monad's `String`/`ByteBuf` payloads are GC-owned, so HarfBuzz must not keep a
/// pointer into one after the call returns. `HB_MEMORY_MODE_DUPLICATE` (mode 0)
/// makes `hb_blob_create` copy the bytes immediately; the source `Ptr` is then
/// free to die with its `Buf E` scope. That copy is what makes loading a font
/// safe without a lifetime annotation the language does not have.
///
/// ## `void` returns and `size_t` counts
///
/// `hb_buffer_destroy`/`hb_font_destroy`/`hb_face_destroy`/`hb_blob_destroy`
/// are `void`, declared `RawIO Unit` (the FFI has no `void` ABI; the wrapper's
/// return cast is the constant 0, as in `sdl3/src/ffi.mo`). The two
/// `get_*` accessors that take an out-count return `Ptr` and the count goes
/// through a `Ptr`-sized word read with `ByteBuf.take_ptr`, which is what keeps
/// a `size_t` from being modelled a second time.

// ─── version ─────────────────────────────────────────────────────────

/// HarfBuzz's version, as a NUL-terminated string it owns. Read with
/// `CString.read`; there is nothing to free.
#[extern "c"]
def hb_version_string : Ptr

// ─── blob: a copy of the font bytes ──────────────────────────────────

/// Wrap `length` bytes at `data`. `mode` 0 is `HB_MEMORY_MODE_DUPLICATE`, which
/// COPIES, so `data` is not retained (see the module note).
#[extern "c"]
def hb_blob_create (data : Ptr) (length : I32) (mode : I32) (user_data : Ptr)
    (destroy : Ptr) : RawIO Ptr

#[extern "c"]
def hb_blob_destroy (b : Ptr) : RawIO Unit

#[extern "c"]
def hb_blob_get_length (b : Ptr) : RawIO I32

/// Whether the blob wraps a readable face: HarfBuzz answers an EMPTY blob for a
/// file it cannot open or parse, so this is the "did the font load" test.
#[extern "c"]
def hb_blob_get_data (b : Ptr) : Ptr

// ─── face ────────────────────────────────────────────────────────────

#[extern "c"]
def hb_face_create (blob : Ptr) (index : U32) : RawIO Ptr

#[extern "c"]
def hb_face_destroy (f : Ptr) : RawIO Unit

/// Font units per em, from the face's `head` table.
#[extern "c"]
def hb_face_get_upem (f : Ptr) : U32

/// How many glyphs the face has.
#[extern "c"]
def hb_face_get_glyph_count (f : Ptr) : U32

// ─── font ────────────────────────────────────────────────────────────

#[extern "c"]
def hb_font_create (face : Ptr) : RawIO Ptr

#[extern "c"]
def hb_font_destroy (f : Ptr) : RawIO Unit

/// Set both scales. Passing `upem` for both makes every advance and offset come
/// back in FONT UNITS, which is what this mote's goldens pin: a pixel figure is
/// then one multiplication away (`canopy_text::scaled`), and no rounding happens
/// inside the library.
#[extern "c"]
def hb_font_set_scale (f : Ptr) (x_scale : I32) (y_scale : I32) : RawIO Unit

/// Fill a `hb_font_extents_t` (48 bytes: `ascender`, `descender`, `line_gap`,
/// then three reserved fields) with the HORIZONTAL extents. `_h_` matters: the
/// vertical ones are a different call and would answer a rotated face's
/// metrics.
#[extern "c"]
def hb_font_get_h_extents (f : Ptr) (extents_out : Ptr) : RawIO Bool

// ─── buffer ──────────────────────────────────────────────────────────

#[extern "c"]
def hb_buffer_create : RawIO Ptr

#[extern "c"]
def hb_buffer_destroy (b : Ptr) : RawIO Unit

/// Add `length` bytes of UTF-8 starting at `text`. `-1` means NUL-terminated;
/// this module always passes a real length, because a Monad `String` is not
/// NUL-terminated in general.
#[extern "c"]
def hb_buffer_add_utf8 (b : Ptr) (text : String) (text_length : I32)
    (item_offset : I32) (item_length : I32) : RawIO Unit

#[extern "c"]
def hb_buffer_set_direction (b : Ptr) (direction : I32) : RawIO Unit

#[extern "c"]
def hb_buffer_set_script (b : Ptr) (script : U32) : RawIO Unit

#[extern "c"]
def hb_buffer_set_language (b : Ptr) (language : Ptr) : RawIO Unit

/// Set a property from the text itself: direction (from the script's own
/// directionality) and script (from the first character with a strong one).
/// `shape` calls this for the AUTO path and skips it when the caller named a
/// direction, which is the only way to shape an LTR string as RTL.
#[extern "c"]
def hb_buffer_guess_segment_properties (b : Ptr) : RawIO Unit

#[extern "c"]
def hb_buffer_get_length (b : Ptr) : U32

// ─── shaping ─────────────────────────────────────────────────────────

/// Shape `b` with `font`. `features` is a `hb_feature_t*` and `num_features` its
/// count; passing `Ptr.null`/`0` is HarfBuzz's "default features", which is what
/// this mote does -- ligatures on, kerning on, per the face's own tables.
#[extern "c"]
def hb_shape (font : Ptr) (b : Ptr) (features : Ptr) (num_features : U32) : RawIO Unit

/// The `hb_glyph_info_t` array. The count arrives through `out_count` (a
/// `Ptr`-sized word), and each element is 20 bytes: `codepoint`, `mask`,
/// `cluster`, and one union field. `shape.mo` reads `codepoint` at +0 and
/// `cluster` at +8.
#[extern "c"]
def hb_buffer_get_glyph_infos (b : Ptr) (out_count : Ptr) : Ptr

/// The `hb_glyph_position_t` array, parallel to the infos, also 20 bytes per
/// element: `x_advance`, `y_advance`, `x_offset`, `y_offset`, and one union
/// field. `shape.mo` reads the four at +0, +4, +8 and +12.
#[extern "c"]
def hb_buffer_get_glyph_positions (b : Ptr) (out_count : Ptr) : Ptr
