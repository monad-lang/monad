/// `SDL_Event` as bytes: the pure decoder.
///
/// `SDL_PollEvent` writes a 128-byte C union, and this binding cannot hand a
/// struct to or from C (`plans/implementations/c-rust-ffi.md`: no
/// struct-by-value, no callbacks). So `ffi.mo` allocates one 128-byte buffer,
/// passes its address, and this module reads the fields back at fixed
/// offsets. Everything here is a pure function of `List U8`, which is what
/// makes it testable without SDL, without a window and without a display --
/// and `src/event_tests.mo` does exactly that, against byte vectors written
/// out by hand from the SDL3 headers.
///
/// ## The ABI this pins
///
/// `sizeof(SDL_Event)` is 128. Every variant starts with the same 20-byte
/// prefix, which is why the type tag and the timestamp can be read without
/// knowing the variant:
///
/// | offset | field                                       |
/// |--------|---------------------------------------------|
/// | 0      | `type` (`Uint32`)                           |
/// | 4      | `reserved` (`Uint32`)                       |
/// | 8      | `timestamp` (`Uint64`, nanoseconds)         |
/// | 16     | `windowID` (`Uint32`)                       |
///
/// then the variant's own fields:
///
/// | variant             | offset | field                            |
/// |---------------------|--------|----------------------------------|
/// | `key`               | 24     | `scancode` (`I32`)               |
/// |                     | 28     | `keycode` (`I32`)                |
/// |                     | 32     | `mod` (`U16`)                    |
/// |                     | 36     | `down` (`bool`, 1 byte)          |
/// |                     | 37     | `repeat` (`bool`, 1 byte)        |
/// | `motion`            | 24     | `state` (`Uint32`)               |
/// |                     | 28     | `x` (`F32`)                      |
/// |                     | 32     | `y` (`F32`)                      |
/// | `button`            | 24     | `button` (`Uint8`)               |
/// |                     | 25     | `down` (`bool`)                  |
/// |                     | 28     | `x` (`F32`)                      |
/// |                     | 32     | `y` (`F32`)                      |
/// | `wheel`             | 28     | `y` (`F32`)                      |
/// | `window`            | 20     | `data1` (`Sint32`)               |
/// |                     | 24     | `data2` (`Sint32`)               |
///
/// Those numbers were read off SDL3 3.4.12's headers and confirmed against
/// a compiled C program's `offsetof` output on this machine. The decoder
/// takes its event-type tags from the same enumeration, so a version whose
/// numbering moved is caught by `Sdl.version_ok` at init rather than by a
/// silently mis-decoded click.
///
/// ## Why an unknown tag is `none`, not an error
///
/// SDL reports a great many events this binding does not model (joystick,
/// audio, sensor, pen, display, ...) and a real application receives all of
/// them. `none` says "not one of ours, keep polling"; a `Result` would make
/// every shell write the same match arm.

/// One decoded SDL event this binding models.
///
/// Named `SdlEvent` rather than `Event` so a caller can import BOTH this and
/// `canopy::types::Event` without one shadowing the other -- which a shell
/// must, since translating between them is its whole job.
///
/// The shapes deliberately mirror `canopy::Event`'s rather than SDL's: a
/// pointer position is `(F64, F64)` in logical units and a key is a NAME,
/// so a shell's translation is a field copy instead of a lookup table.
///
/// ## Every variant carries its `window`
///
/// `SDL_Event` has a `windowID` at byte 16 of EVERY variant, and a process may own
/// several windows (`scripts/check-canopy-windows.sh` proves the platform allows it:
/// two windows, distinct ids, per-window delivery). A decoder that dropped the id made
/// every event unattributable, so a multi-window loop could not tell which window a
/// click belonged to. It is the SDL window id, `0` when the event has none (`SDL_EVENT_
/// QUIT` is a process-level request and reports 0) -- a sentinel no real window has,
/// because SDL never allocates 0.
pub type SdlEvent {
    /// The window's pixel size changed. `(width, height)`.
    resized (window : I64) (w : I64) (h : I64),
    /// A pointer moved to `(x, y)`, relative to the window.
    mouse_moved (window : I64) (x : F64) (y : F64),
    /// A button went down (`down = true`) or up at `(x, y)`.
    /// `button` is 1 = left, 2 = middle, 3 = right, SDL's own numbering.
    mouse_button (window : I64) (button : I64) (down : Bool) (x : F64) (y : F64),
    /// The wheel moved; `y` is positive away from the user.
    wheel (window : I64) (x : F64) (y : F64),
    /// A key went down or up. `key` is `Key.name`'s spelling -- "Return",
    /// "Tab", "a" -- and `mods` is a bit set (`Key.shift` and friends).
    key (window : I64) (key : String) (down : Bool) (repeat : Bool) (mods : I64),
    /// Text input: the characters a key press produced, AFTER composition
    /// and dead-key handling. This is what a text field inserts.
    text_input (window : I64) (text : String),
    /// The user asked to close the window.
    quit (window : I64),
}

// ─── The tags ────────────────────────────���───────────────────────────

/// `SDL_EVENT_QUIT`.
pub def tag_quit : I64 := 0x100

/// `SDL_EVENT_WINDOW_RESIZED`.
pub def tag_window_resized : I64 := 0x206

/// `SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED`.
pub def tag_window_pixel_size : I64 := 0x207

/// `SDL_EVENT_WINDOW_CLOSE_REQUESTED`.
pub def tag_window_close : I64 := 0x210

/// `SDL_EVENT_KEY_DOWN`.
pub def tag_key_down : I64 := 0x300

/// `SDL_EVENT_TEXT_INPUT`.
pub def tag_text_input : I64 := 0x303

/// `SDL_EVENT_MOUSE_MOTION`.
pub def tag_mouse_motion : I64 := 0x400

/// `SDL_EVENT_MOUSE_BUTTON_DOWN`.
pub def tag_mouse_down : I64 := 0x401

/// `SDL_EVENT_MOUSE_BUTTON_UP`.
pub def tag_mouse_up : I64 := 0x402

/// `SDL_EVENT_MOUSE_WHEEL`.
pub def tag_mouse_wheel : I64 := 0x403

// ─── Reading the buffer ──────────────────────────────────────────────

/// The byte at `i`, or 0 past the end. Total, because a truncated buffer is
/// a programming error rather than a case a caller can act on, and the
/// alternative (a `Result` threaded through every field read) would make the
/// decoder unreadable to guard a buffer this module allocates itself.
#[terminating]
def byte_at (bs : List U8) (i : I64) : I64 :=
    match bs {
        List.empty => 0i64,
        List.cons hd tl =>
            if I64.beq i 0i64
            then U8.to_i64 hd
            else byte_at tl (i - 1i64),
    }

/// The little-endian `U32` at `i`. Every SDL-supported target this binding
/// targets is little-endian; a big-endian port would need a byte order
/// parameter, and inventing one now would be a knob with no caller.
pub def uint_at (bs : List U8) (i : I64) : I64 :=
    byte_at bs i
        + (byte_at bs (i + 1i64) * 256i64)
        + (byte_at bs (i + 2i64) * 65536i64)
        + (byte_at bs (i + 3i64) * 16777216i64)

/// The `Sint32` at `i`, sign-extended. A window's `data1`/`data2` are
/// `Sint32`, and a negative one (a window dragged off the top-left) must
/// arrive negative rather than as 4 billion.
pub def int_at (bs : List U8) (i : I64) : I64 :=
    let raw : I64 := uint_at bs i in
    if I64.lt raw 2147483648i64
    then raw
    else raw - 4294967296i64

/// The `Uint16` at `i` -- a key's modifier mask.
pub def uint16_at (bs : List U8) (i : I64) : I64 :=
    byte_at bs i + (byte_at bs (i + 1i64) * 256i64)

/// The `F32` at `i`, widened to `F64`. An SDL coordinate is a float, and
/// the whole rest of Canopy works in `F64`.
pub def f32_at (bs : List U8) (i : I64) : F64 :=
    F32.to_f64 (F32.of_bits (I64.to_u32 (uint_at bs i)))

/// The `bool` at `i` as a `Bool`. C's `bool` is one byte, 0 or 1.
pub def bool_at (bs : List U8) (i : I64) : Bool :=
    I64.beq (byte_at bs i) 1i64

// ─── The tags ────────────────────────────────────────────────────────

/// The SDL window id the event names, or `0` for an event with none.
///
/// `windowID` is a `Uint32` at byte 16 of EVERY `SDL_Event` variant, which the earlier
/// decoder read past: it made every event unattributable, so a loop owning more than one
/// window could not tell which one a click belonged to. `0` is SDL's "no window" (a
/// process-level `SDL_EVENT_QUIT` reports it) and is never an allocated window id.
pub def window_of (bs : List U8) : I64 :=
    if I64.lt (List.length bs) 20i64 then 0i64 else uint_at bs 16i64

/// The event's `type` tag, or `-1` when the buffer is too short to hold one.
pub def type_of (bs : List U8) : I64 :=
    if I64.lt (List.length bs) 4i64 then (-1i64) else uint_at bs 0i64

// ─── Key names ───────────────────────────────────────────────────────

/// SDL's `SDL_Keycode` for the keys Canopy has a NAME for, and the name.
///
/// Keyed on the keycode's low 32 bits, because an SDL keycode carries
/// `SDLK_SCANCODE_MASK` (1 << 30) for the non-printing keys while the
/// printable ones are their ASCII value -- so "Return" is 0x4000000D and
/// "a" is 0x61. Both are in the table as they are; no masking happens
/// because no two entries collide.
///
/// A keycode this table does not name decodes to `none`, and the caller
/// drops the event. That is deliberate: a `canopy::Event.key_down` carries a
/// `String`, and inventing a spelling for every key SDL knows (a hundred
/// and thirty of them) is a table nobody asked for. A shell that needs one
/// adds a row.
pub def key_name_of (keycode : I64) : Option String := key_table keycode

/// The keycode -> name table, as one `match`. A `match` rather than a list
/// of pairs so the checker can see every row and the compiler folds it.
def key_table (keycode : I64) : Option String :=
    if I64.beq keycode 0x61i64 then Option.some "a"
    else if I64.beq keycode 0x62i64 then Option.some "b"
    else if I64.beq keycode 0x63i64 then Option.some "c"
    else if I64.beq keycode 0x64i64 then Option.some "d"
    else if I64.beq keycode 0x65i64 then Option.some "e"
    else if I64.beq keycode 0x66i64 then Option.some "f"
    else if I64.beq keycode 0x67i64 then Option.some "g"
    else if I64.beq keycode 0x68i64 then Option.some "h"
    else if I64.beq keycode 0x69i64 then Option.some "i"
    else if I64.beq keycode 0x6Ai64 then Option.some "j"
    else if I64.beq keycode 0x6Bi64 then Option.some "k"
    else if I64.beq keycode 0x6Ci64 then Option.some "l"
    else if I64.beq keycode 0x6Di64 then Option.some "m"
    else if I64.beq keycode 0x6Ei64 then Option.some "n"
    else if I64.beq keycode 0x6Fi64 then Option.some "o"
    else if I64.beq keycode 0x70i64 then Option.some "p"
    else if I64.beq keycode 0x71i64 then Option.some "q"
    else if I64.beq keycode 0x72i64 then Option.some "r"
    else if I64.beq keycode 0x73i64 then Option.some "s"
    else if I64.beq keycode 0x74i64 then Option.some "t"
    else if I64.beq keycode 0x75i64 then Option.some "u"
    else if I64.beq keycode 0x76i64 then Option.some "v"
    else if I64.beq keycode 0x77i64 then Option.some "w"
    else if I64.beq keycode 0x78i64 then Option.some "x"
    else if I64.beq keycode 0x79i64 then Option.some "y"
    else if I64.beq keycode 0x7Ai64 then Option.some "z"
    else if I64.beq keycode 0x30i64 then Option.some "0"
    else if I64.beq keycode 0x31i64 then Option.some "1"
    else if I64.beq keycode 0x32i64 then Option.some "2"
    else if I64.beq keycode 0x33i64 then Option.some "3"
    else if I64.beq keycode 0x34i64 then Option.some "4"
    else if I64.beq keycode 0x35i64 then Option.some "5"
    else if I64.beq keycode 0x36i64 then Option.some "6"
    else if I64.beq keycode 0x37i64 then Option.some "7"
    else if I64.beq keycode 0x38i64 then Option.some "8"
    else if I64.beq keycode 0x39i64 then Option.some "9"
    // The punctuation keys, named as `KeyboardEvent.key` names them: the
    // shifted and unshifted character for the same physical key are separate
    // rows, because that is what a text field inserts. Without these an app
    // could not see "+", "-" or any bracket at all -- `canopy_counter`'s
    // documented "+ / - to change" did nothing, silently.
    else if I64.beq keycode 0x2Di64 then Option.some "-"
    else if I64.beq keycode 0x3Di64 then Option.some "="
    else if I64.beq keycode 0x5Bi64 then Option.some "["
    else if I64.beq keycode 0x5Di64 then Option.some "]"
    else if I64.beq keycode 0x3Bi64 then Option.some ";"
    else if I64.beq keycode 0x27i64 then Option.some "'"
    else if I64.beq keycode 0x2Ci64 then Option.some ","
    else if I64.beq keycode 0x2Ei64 then Option.some "."
    else if I64.beq keycode 0x2Fi64 then Option.some "/"
    else if I64.beq keycode 0x5Ci64 then Option.some "\\"
    else if I64.beq keycode 0x60i64 then Option.some "`"
    // The SHIFTED punctuation. SDL puts the shifted CHARACTER in `key.key`, so
    // "+" arrives as 0x2B and never as the "=" (0x3D) of the same physical key.
    // Both rows are needed: an app that wants "+" reads it directly, and a text
    // field inserts whichever character the layout produced.
    else if I64.beq keycode 0x2Bi64 then Option.some "+"
    else if I64.beq keycode 0x5Fi64 then Option.some "_"
    else if I64.beq keycode 0x7Bi64 then Option.some "{"
    else if I64.beq keycode 0x7Di64 then Option.some "}"
    else if I64.beq keycode 0x3Ai64 then Option.some ":"
    else if I64.beq keycode 0x22i64 then Option.some "\""
    else if I64.beq keycode 0x3Ci64 then Option.some "<"
    else if I64.beq keycode 0x3Ei64 then Option.some ">"
    else if I64.beq keycode 0x3Fi64 then Option.some "?"
    else if I64.beq keycode 0x7Ci64 then Option.some "|"
    else if I64.beq keycode 0x7Ei64 then Option.some "~"
    else if I64.beq keycode 0x28i64 then Option.some "("
    else if I64.beq keycode 0x29i64 then Option.some ")"
    else if I64.beq keycode 0x21i64 then Option.some "!"
    else if I64.beq keycode 0x40i64 then Option.some "@"
    else if I64.beq keycode 0x23i64 then Option.some "#"
    else if I64.beq keycode 0x24i64 then Option.some "$"
    else if I64.beq keycode 0x25i64 then Option.some "%"
    else if I64.beq keycode 0x5Ei64 then Option.some "^"
    else if I64.beq keycode 0x26i64 then Option.some "&"
    else if I64.beq keycode 0x2Ai64 then Option.some "*"
    // The named keys below are spelled in `canopy::keys`'s vocabulary, which
    // is the browser's (`KeyboardEvent.key`) so `canopy_web` needs no table of
    // its own. Two spellings differ from SDL's keycode names and getting them
    // wrong is SILENT: `keys.handle_key` compares `"Enter"` and `"ArrowLeft"`
    // exactly, so a table emitting `"Return"`/`"Left"` made every Enter and
    // every arrow a no-op in every text field, with no diagnostic anywhere.
    // `event_tests.mo` pins each row against `canopy::keys`'s constants.
    else if I64.beq keycode 0x20i64 then Option.some "Space"
    else if I64.beq keycode 0x0Di64 then Option.some "Enter"
    else if I64.beq keycode 0x09i64 then Option.some "Tab"
    else if I64.beq keycode 0x08i64 then Option.some "Backspace"
    else if I64.beq keycode 0x1Bi64 then Option.some "Escape"
    else if I64.beq keycode 0x7Fi64 then Option.some "Delete"
    else if I64.beq keycode 0x40000049i64 then Option.some "Insert"
    else if I64.beq keycode 0x4000004Ai64 then Option.some "Home"
    else if I64.beq keycode 0x4000004Di64 then Option.some "End"
    else if I64.beq keycode 0x4000004Bi64 then Option.some "PageUp"
    else if I64.beq keycode 0x4000004Ei64 then Option.some "PageDown"
    else if I64.beq keycode 0x4000004Fi64 then Option.some "ArrowRight"
    else if I64.beq keycode 0x40000050i64 then Option.some "ArrowLeft"
    else if I64.beq keycode 0x40000051i64 then Option.some "ArrowDown"
    else if I64.beq keycode 0x40000052i64 then Option.some "ArrowUp"
    else if I64.beq keycode 0x4000003Ai64 then Option.some "F1"
    else if I64.beq keycode 0x4000003Bi64 then Option.some "F2"
    else if I64.beq keycode 0x4000003Ci64 then Option.some "F3"
    else if I64.beq keycode 0x4000003Di64 then Option.some "F4"
    // The modifier keys themselves. SDL reports a Shift PRESS as a key event
    // with the SHIFT bit already set in `mod`, so a shortcut handler that
    // matches "Shift" wants these named too (`SDLK_LSHIFT` = 0x400000E1,
    // its right-hand sibling 0x400000E5).
    else if I64.beq keycode 0x400000E1i64 then Option.some "Shift"
    else if I64.beq keycode 0x400000E5i64 then Option.some "Shift"
    else if I64.beq keycode 0x400000E0i64 then Option.some "Ctrl"
    else if I64.beq keycode 0x400000E4i64 then Option.some "Ctrl"
    else if I64.beq keycode 0x400000E2i64 then Option.some "Alt"
    else if I64.beq keycode 0x400000E6i64 then Option.some "Alt"
    else if I64.beq keycode 0x400000E3i64 then Option.some "Gui"
    else if I64.beq keycode 0x400000E7i64 then Option.some "Gui"
    else Option.none

// ─── The modifier bits ───────────────────────────────────────────────

/// `SDL_KMOD_LSHIFT | SDL_KMOD_RSHIFT`.
pub def mod_shift : I64 := 3

/// `SDL_KMOD_LCTRL | SDL_KMOD_RCTRL`.
pub def mod_ctrl : I64 := 192

/// `SDL_KMOD_LALT | SDL_KMOD_RALT`.
pub def mod_alt : I64 := 768

/// `SDL_KMOD_LGUI | SDL_KMOD_RGUI`.
pub def mod_gui : I64 := 3072

/// The modifiers `mods` carries, as one bit set. `Key.shift`/`.ctrl`/... .
pub def has_mod (mods : I64) (bit : I64) : Bool :=
    Bool.not (I64.beq (I64.and mods bit) 0i64)

// ─── The decoder ─────────────────────────────────────────────────────

/// Decode one `SDL_Event` from its 128 bytes.
///
/// `none` for any tag this binding does not model -- see the module doc for
/// why that is not an error.
pub def decode (bs : List U8) : Option SdlEvent :=
    let tag : I64 := type_of bs in
    if I64.beq tag tag_quit
    then Option.some (SdlEvent.quit (window_of bs))
    else if I64.beq tag tag_window_close
    then Option.some (SdlEvent.quit (window_of bs))
    else if I64.beq tag tag_window_resized
    then Option.some (SdlEvent.resized (window_of bs) (int_at bs 20i64) (int_at bs 24i64))
    // A PIXEL-size change is NOT a resize: `data1`/`data2` here are the new
    // pixel extent, not the logical one, and reporting it as a resize would
    // re-lay the tree out at the display scale (twice the size on a Retina
    // display). The density is read from the window when a frame is allocated
    // instead (`sdl3::Window.pixel_extent`), so nothing is lost by ignoring it:
    // SDL sends a WINDOW_RESIZED alongside whenever the logical size changed
    // too. See `event_tests.mo`'s `test_a_pixel_size_change_is_not_a_resize`.
    else if I64.beq tag tag_mouse_motion
    then Option.some (SdlEvent.mouse_moved (window_of bs) (f32_at bs 28i64) (f32_at bs 32i64))
    else if I64.beq tag tag_mouse_down
    then decode_button bs true
    else if I64.beq tag tag_mouse_up
    then decode_button bs false
    else if I64.beq tag tag_mouse_wheel
    then Option.some (SdlEvent.wheel (window_of bs) 0.0 (f32_at bs 28i64))
    else if I64.beq tag tag_key_down
    then decode_key bs true
    else if I64.beq tag (tag_key_down + 1i64)
    then decode_key bs false
    else if I64.beq tag tag_text_input
    then decode_text bs
    else Option.none

/// A button event's fields: the button number at 24, `down` at 25, then the
/// position at 28/32.
def decode_button (bs : List U8) (down : Bool) : Option SdlEvent :=
    Option.some (SdlEvent.mouse_button (window_of bs) (byte_at bs 24i64) down
        (f32_at bs 28i64) (f32_at bs 32i64))

/// A key event's fields: keycode at 28, modifiers at 32, `repeat` at 37.
/// A keycode this binding has no name for yields `none`.
def decode_key (bs : List U8) (down : Bool) : Option SdlEvent :=
    match key_name_of (int_at bs 28i64) {
        Option.some name =>
            Option.some (SdlEvent.key (window_of bs) name down (bool_at bs 37i64)
                (uint16_at bs 32i64)),
        Option.none => Option.none,
    }

/// A text-input event carries a `const char *text` at offset 24. A pointer
/// is not something a pure byte decoder can follow, so the TEXT is read by
/// the FFI layer and handed in; this decoder cannot produce it and says so
/// by returning `none`. `ffi.mo`'s `poll` builds the event instead.
///
/// Kept as a named def rather than inlined so this limitation is stated
/// where a reader looks for it, and so `decode`'s chain stays one shape.
def decode_text (bs : List U8) : Option SdlEvent :=
    Option.none

/// The window an event belongs to, read back out of the decoded variant.
///
/// The accessor a multi-window loop dispatches on: `0` means "no window" (a
/// process-level `SDL_EVENT_QUIT`), which a loop answers by closing every window.
pub def SdlEvent.window_of_event (ev : SdlEvent) : I64 :=
    match ev {
        SdlEvent.resized win _ _ => win,
        SdlEvent.mouse_moved win _ _ => win,
        SdlEvent.mouse_button win _ _ _ _ => win,
        SdlEvent.wheel win _ _ => win,
        SdlEvent.key win _ _ _ _ => win,
        SdlEvent.text_input win _ => win,
        SdlEvent.quit win => win,
    }

/// Whether a decoded event's tag means "the window is gone" -- the loop's
/// exit condition, in one place so a shell does not re-derive it.
pub def is_close (ev : SdlEvent) : Bool :=
    match ev {
        SdlEvent.quit _ => true,
        _ => false,
    }
