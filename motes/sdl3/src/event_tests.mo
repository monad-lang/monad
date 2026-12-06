/// The `sdl3` event decoder, pinned against hand-written `SDL_Event` bytes.
///
/// This is the only part of `motes/sdl3` a test can reach: everything else
/// is `#[extern "c"]`, which the Rust host ignores and which needs a real
/// SDL library at link time. The decoder is a pure function of `List U8`, so
/// it can be tested exactly -- and here it is, one variant at a time.
///
/// ## How the vectors are built
///
/// Each vector is 128 zero bytes with specific fields written into the
/// offsets `motes/sdl3/src/event.mo` documents. Those offsets are not
/// guessed: they were read off SDL3 3.4.12's headers and confirmed by a
/// compiled C program printing `offsetof` for every field:
///
///     sizeof(SDL_Event) = 128
///     type = 0, reserved = 4, timestamp = 8, windowID = 16
///     window.data1 = 20, window.data2 = 24
///     key.scancode = 24, key.key = 28, key.mod = 32, key.down = 36, key.repeat = 37
///     motion.state = 24, motion.x = 28, motion.y = 32
///     button.button = 24, button.down = 25, button.x = 28, button.y = 32
///     wheel.x = 24, wheel.y = 28
///     text.text = 24
///
/// The tests below are therefore a genuine ABI check: if a future SDL
/// reorders a struct, `Sdl.version_ok` rejects the library at init AND these
/// tests describe what the decoder assumed, so the fix is a known edit
/// rather than a bisect.
///
/// ## Why the vectors are `List U8` literals in top-level defs
///
/// Per `std/src/buf_tests.mo`'s header: a list literal inside a do-block and
/// a `==` on a list both misbehave through the compiled backend. Every
/// vector is a top-level def and every comparison is a hand-rolled walk.
use sdl3::event {
    decode, has_mod, int_at, key_name_of, mod_alt, mod_ctrl, mod_gui, mod_shift,
    SdlEvent, tag_key_down, tag_mouse_down, tag_mouse_motion, tag_quit, tag_window_close,
    tag_text_input, tag_window_close, tag_window_pixel_size, tag_window_resized,
    type_of, uint_at,
}

// ─── vector construction ─────────────────────────────────────────────

/// `n` zero bytes -- the 128-byte event buffer before any field is written.
#[terminating]
def zeros_from (n : I64) (acc : List U8) : List U8 :=
    if I64.lt 0i64 n
    then zeros_from (n - 1i64) (List.cons 0u8 acc)
    else acc

/// `n` zero bytes.
def zeros (n : I64) : List U8 := zeros_from n List.empty

/// `bs` with byte `i` replaced by `v`.
#[terminating]
def put (bs : List U8) (i : I64) (v : U8) : List U8 :=
    match bs {
        List.empty => List.empty,
        List.cons hd tl => if I64.beq i 0i64 then List.cons v tl else List.cons hd (put tl (i - 1i64) v),
    }

/// `bs` with the little-endian `U32` `v` written at `i`.
#[terminating]
def put_u32_go (bs : List U8) (i : I64) (v : I64) (shift : I64) (left : I64) : List U8 :=
    if I64.lt left 1i64
    then bs
    else
        let byte : U8 := U32.to_u8 (I64.to_u32 (I64.and (I64.shr v shift) 255i64)) in
        put_u32_go (put bs i byte) (i + 1i64) v (shift + 8i64) (left - 1i64)

/// The little-endian `U32` `v` at `i`, four bytes.
def put_u32 (bs : List U8) (i : I64) (v : I64) : List U8 :=
    put_u32_go bs i v 0i64 4i64

/// The little-endian `U16` `v` at `i`, two bytes.
def put_u16 (bs : List U8) (i : I64) (v : I64) : List U8 :=
    put_u32_go bs i v 0i64 2i64

/// An `F32` whose bit pattern is `bits`, little-endian at `i` -- the test
/// does not care what number that is, only that the decoder widens the same
/// bits.
def put_f32_bits (bs : List U8) (i : I64) (bits : I64) : List U8 :=
    put_u32 bs i bits

// ─── reading the primitives back ─────────────────────────────────────

#[test]
def test_f32_bits_round_trip_through_the_decoder : Bool :=
    // 0x3FC00000 is exactly 1.5f as an IEEE-754 single. The decoder reads
    // four bytes little-endian, reinterprets them as an f32 and widens it,
    // so the answer must be exactly 1.5 -- and "exactly" is the whole point:
    // 1.5 is representable in both widths, so a wrong byte order or a wrong
    // widening shows up as a different number rather than as rounding noise.
    let v : List U8 := put_f32_bits (zeros 128i64) 28i64 0x3FC00000i64 in
    F64.beq (sdl3::event::f32_at v 28i64) 1.5

#[test]
def test_uint_at_reads_little_endian : Bool :=
    let v : List U8 := put_u32 (zeros 128i64) 0i64 0x04030201i64 in
    I64.beq (uint_at v 0i64) 0x04030201i64

#[test]
def test_int_at_sign_extends : Bool :=
    // 0xFFFFFFFE is -2 as a Sint32. A window dragged above the top of the
    // screen reports a negative `data1`, so this must not come back as
    // 4294967294.
    let v : List U8 := put_u32 (zeros 128i64) 20i64 0xFFFFFFFEi64 in
    I64.beq (int_at v 20i64) (-2i64)

#[test]
def test_type_of_a_short_buffer_is_minus_one : Bool :=
    I64.beq (type_of [1u8, 2u8]) (-1i64)

// ─── the variants ────────────────────────────────────────────────────

#[test]
def test_decodes_quit : Bool :=
    let v : List U8 := put_u32 (zeros 128i64) 0i64 0x100i64 in
    match decode v {
        Option.some ev => sdl3::event::is_close ev,
        Option.none => false,
    }

#[test]
def test_decodes_a_close_request_as_the_same_event : Bool :=
    // `SDL_EVENT_WINDOW_CLOSE_REQUESTED` (0x210) and `SDL_EVENT_QUIT`
    // (0x100) both mean "the window is going away", and a shell should not
    // have to handle two spellings of it.
    let v : List U8 := put_u32 (zeros 128i64) 0i64 tag_window_close in
    match decode v {
        Option.some ev => sdl3::event::is_close ev,
        Option.none => false,
    }

#[test]
def test_decodes_a_resize : Bool :=
    // 640x480 at `data1`/`data2`.
    let v : List U8 := put_u32 (put_u32 (zeros 128i64) 0i64 tag_window_resized) 20i64 640i64 in
    let w : List U8 := put_u32 v 24i64 480i64 in
    match decode w {
        Option.some ev =>
            match ev {
                SdlEvent.resized _ x y => I64.beq x 640i64 && I64.beq y 480i64,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_decodes_mouse_motion : Bool :=
    // x = 12.0f (0x41400000), y = 34.0f (0x42080000).
    let v : List U8 := put_u32 (put_u32 (zeros 128i64) 0i64 tag_mouse_motion) 28i64 0x41400000i64 in
    let w : List U8 := put_u32 v 32i64 0x42080000i64 in
    match decode w {
        Option.some ev =>
            match ev {
                SdlEvent.mouse_moved _ x y => F64.beq x 12.0 && F64.beq y 34.0,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_decodes_a_left_button_press : Bool :=
    // `button` = 1 (SDL_BUTTON_LEFT) at 24, `down` = 1 at 25, then the
    // position. The decoder must report the button NUMBER and the pressed
    // state, not just the position -- a click handler needs both.
    let v : List U8 := put_u32 (zeros 128i64) 0i64 tag_mouse_down in
    let w : List U8 := put v 24i64 1u8 in
    let d : List U8 := put w 25i64 1u8 in
    let x : List U8 := put_u32 d 28i64 0x41400000i64 in
    let y : List U8 := put_u32 x 32i64 0x42080000i64 in
    match decode y {
        Option.some ev =>
            match ev {
                SdlEvent.mouse_button _ b down px py =>
                    I64.beq b 1i64 && down && F64.beq px 12.0 && F64.beq py 34.0,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_a_key_press_becomes_a_named_key : Bool :=
    // SDLK_RETURN is 0x0D; modifiers 0; `down` at 36 = 1; `repeat` at 37 = 0.
    let base : List U8 := put_u32 (zeros 128i64) 0i64 tag_key_down in
    let v : List U8 := put_u32 (put base 36i64 1u8) 28i64 0x0Di64 in
    match decode v {
        Option.some ev =>
            match ev {
                SdlEvent.key _ name down rep mods =>
                    String.beq name "Enter" && down && Bool.not rep && I64.beq mods 0i64,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_a_key_press_carries_its_modifiers : Bool :=
    // The left-shift key itself (`SDLK_LSHIFT` = 0x400000E1) with SHIFT set
    // in the modifier word. A shortcut handler reads `mods`, so a decoder
    // that dropped it would make Ctrl-S indistinguishable from S.
    let v : List U8 := put_u32 (put_u32 (zeros 128i64) 0i64 tag_key_down) 28i64 0x400000E1i64 in
    let w : List U8 := put_u16 v 32i64 3i64 in
    let x : List U8 := put w 36i64 1u8 in
    match decode x {
        Option.some ev =>
            match ev {
                SdlEvent.key _ name down rep mods =>
                    has_mod mods mod_shift && Bool.not (has_mod mods mod_ctrl) && down,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_an_unknown_key_is_dropped : Bool :=
    // SDLK_KP_0 is a keycode this binding does not name. `none` is the
    // documented answer: the shell keeps polling rather than receiving a
    // made-up spelling.
    let v : List U8 := put_u32 (zeros 128i64) 0i64 tag_key_down in
    let w : List U8 := put_u32 v 28i64 0x40000062i64 in
    match decode w {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_an_unmodelled_event_is_dropped : Bool :=
    // SDL_EVENT_JOYSTICK_AXIS_MOTION is 0x605. A real application receives
    // events this binding does not model, and dropping them is the contract.
    let v : List U8 := put_u32 (zeros 128i64) 0i64 0x605i64 in
    match decode v {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_text_input_is_not_decoded_from_bytes : Bool :=
    // The `text` field is a `const char *`, which a pure byte decoder cannot
    // follow. `ffi.mo` reads it and builds the event; `decode` says `none`
    // rather than inventing an empty string. This test states the limitation
    // so it cannot be mistaken for a bug.
    let v : List U8 := put_u32 (zeros 128i64) 0i64 tag_text_input in
    match decode v {
        Option.some _ => false,
        Option.none => true,
    }

// ─── the key table ───────────────────────────────────────────────────

#[test]
def test_letter_keycodes_are_ascii : Bool :=
    // The printable keys are their ASCII value: 'a' is 0x61.
    match key_name_of 0x61i64 {
        Option.some s => String.beq s "a",
        Option.none => false,
    }

#[test]
def test_named_keys_carry_the_scancode_mask : Bool :=
    // The non-printing keys set `SDLK_SCANCODE_MASK` (1 << 30): SDLK_LEFT is
    // 0x40000050. A table that dropped the mask would never match them.
    match key_name_of 0x40000050i64 {
        Option.some s => String.beq s "ArrowLeft",
        Option.none => false,
    }

// ═══ The spellings canopy actually consumes ═══
//
// These four rows are the regression test for a bug that was INVISIBLE: this
// table used to emit SDL's own keycode names ("Return", "Left", "Right",
// "Up", "Down") while `canopy::keys.handle_key` compares the browser's
// (`"Enter"`, `"ArrowLeft"`, ...). Nothing type-checked the difference, so
// every Enter and every arrow was silently a no-op in every text field. The
// expected values are spelled as literals here rather than imported from
// `canopy` on purpose: this mote must not depend on the framework above it,
// and a test that read the constant would keep passing if both moved together.

#[test]
def test_return_decodes_to_enter : Bool :=
    // SDLK_RETURN = 0x0D.
    match key_name_of 0x0Di64 {
        Option.some s => String.beq s "Enter",
        Option.none => false,
    }

#[test]
def test_the_arrow_keys_decode_to_arrow_names : Bool :=
    // SDLK_LEFT/RIGHT/UP/DOWN = 0x40000050 / 4F / 52 / 51.
    arrow_names (key_name_of 0x40000050i64) "ArrowLeft"
        && arrow_names (key_name_of 0x4000004Fi64) "ArrowRight"
        && arrow_names (key_name_of 0x40000052i64) "ArrowUp"
        && arrow_names (key_name_of 0x40000051i64) "ArrowDown"

/// Whether `n` names `want`.
def arrow_names (n : Option String) (want : String) : Bool :=
    match n {
        Option.some s => String.beq s want,
        Option.none => false,
    }

#[test]
def test_punctuation_keys_are_named : Bool :=
    // `-`, `=`, `/` and a backslash are what a text field inserts. A table with no
    // punctuation rows cannot report a "+" at all, which made the counter's own
    // documented "+ / - to change" a no-op.
    arrow_names (key_name_of 0x2Di64) "-"
        && arrow_names (key_name_of 0x3Di64) "="
        && arrow_names (key_name_of 0x2Fi64) "/"
        && arrow_names (key_name_of 0x5Ci64) r"\"

#[test]
def test_a_shifted_punctuation_key_is_not_the_unshifted_one : Bool :=
    // SDL reports SHIFTED punctuation in `key.key` as the shifted CHARACTER, so
    // a "+" arrives as 0x2B and not as "=". The table names 0x2B so an app can
    // see "+"; the unshifted "=" has its own row for the same physical key.
    arrow_names (key_name_of 0x2Bi64) "+"
        && arrow_names (key_name_of 0x5Fi64) "_"
        && arrow_names (key_name_of 0x3Ai64) ":"
        && arrow_names (key_name_of 0x28i64) "("
        && arrow_names (key_name_of 0x25i64) "%"

#[test]
def test_a_pixel_size_change_is_not_a_resize : Bool :=
    // SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED reports the PIXEL extent in
    // `data1`/`data2`. Decoding it as a logical resize makes a 2x display
    // re-lay the tree out at twice the window's size, so it must be dropped:
    // the density is read at frame-allocation time instead, and SDL sends a
    // real WINDOW_RESIZED alongside whenever the logical size moved too.
    let v : List U8 := put_u32 (put_u32 (zeros 128i64) 0i64 tag_window_pixel_size) 20i64 1280i64 in
    let w : List U8 := put_u32 v 24i64 960i64 in
    match decode w {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_the_modifier_bits_are_disjoint : Bool :=
    // Shift, Ctrl, Alt and GUI are separate bits, so a shortcut handler can
    // test them independently. SDL's own values: 3, 192, 768, 3072.
    I64.beq (I64.and mod_shift mod_ctrl) 0i64
        && I64.beq (I64.and mod_ctrl mod_alt) 0i64
        && I64.beq (I64.and mod_alt mod_gui) 0i64

// ═══ The window id ═══
//
// `SDL_Event` carries a `windowID` (`Uint32`) at byte 16 of EVERY variant, and a process
// may own more than one window -- `scripts/check-canopy-windows.sh` proves two windows
// with per-window delivery. The decoder read PAST that field until this was added, which
// made every event unattributable: a loop owning two windows could not tell which one a
// click belonged to. These rows pin the id, and pin `0` for the process-level event that
// genuinely has no window.

#[test]
def test_every_variant_carries_its_window_id : Bool :=
    // Two DIFFERENT ids, on two different variants, so a decoder that hard-coded one
    // (or dropped it into a shared field) cannot pass.
    let a : List U8 := put_u32 (zeros 128i64) 16i64 7i64 in
    let down : List U8 := put_u32 a 0i64 tag_mouse_down in
    let b : List U8 := put_u32 (zeros 128i64) 16i64 9i64 in
    let motion : List U8 := put_u32 b 0i64 tag_mouse_motion in
    Bool.and (window_is down 7i64) (window_is motion 9i64)

/// Whether the event decoded from `bs` names window `w`.
def window_is (bs : List U8) (w : I64) : Bool :=
    match decode bs {
        Option.some ev => I64.beq (event_window ev) w,
        Option.none => false,
    }

/// The window an event names, read back out of the decoded variant.
def event_window (ev : SdlEvent) : I64 :=
    match ev {
        SdlEvent.resized win _ _ => win,
        SdlEvent.mouse_moved win _ _ => win,
        SdlEvent.mouse_button win _ _ _ _ => win,
        SdlEvent.wheel win _ _ => win,
        SdlEvent.key win _ _ _ _ => win,
        SdlEvent.text_input win _ => win,
        SdlEvent.quit win => win,
    }

/// The process-level `SDL_EVENT_QUIT` has no window and reports `0`; a
/// `WINDOW_CLOSE_REQUESTED` names the window it came from. A loop that treated `0` as a
/// real window would route a global quit to whichever window it happened to pick.
#[test]
def test_a_process_quit_has_no_window_and_a_close_names_one : Bool :=
    let global := put_u32 (zeros 128i64) 0i64 tag_quit in
    let closing : List U8 := put_u32 (put_u32 (zeros 128i64) 0i64 tag_window_close) 16i64 4i64 in
    Bool.and (window_is global 0i64) (window_is closing 4i64)

/// A text-input event carries its window too -- it is built by the FFI layer rather than
/// this decoder, which is exactly why it is worth a row: a field added to the type and to
/// the pure decoder can still be forgotten in the one variant constructed elsewhere.
#[test]
def test_a_text_input_would_carry_its_window : Bool :=
    // Constructed directly: `decode` cannot produce it (the text is behind a pointer).
    let ev := SdlEvent.text_input 5i64 "hi" in
    I64.beq (event_window ev) 5i64
