// Phase 6 decode tests: feed wire strings to `Input.decode` and
// assert the events. The decoder is pure, so every case is a plain
// `==` on the decoded list against a literal one (the derived `BEq`
// on `Event`).
//
// The leftover half of `decode`'s result gets as much attention as the
// events: an incomplete sequence MUST come back whole (from its ESC),
// because the reader's contract is to prefix it to the next chunk.

use lib::types {Event, Key, MouseEvent, MouseButton}
use lib::input {
    Input.decode, Input.pending_escape, Input.step, Input.pasting, Input.paste_cap,
    InputReader, PasteState, input_reader,
}
use std::list {}

def decoded_events (s : String) : List Event :=
    match Input.decode s {
        Pair.pair evs _ => evs
    }

def decoded_leftover (s : String) : String :=
    match Input.decode s {
        Pair.pair _ left => left
    }

/// Element-wise list equality: comparing `List Event` values with `==`
/// rides the generic `BEq (List A)` instance, whose dispatch is the
/// runtime bug `core.mo`'s hand-rolled `Screen` instance exists to
/// avoid -- so these tests compare one element at a time.
def events_be (a : List Event) (b : List Event) : Bool :=
    match a {
        empty => List.length b == 0,
        cons x xs =>
            match b {
                empty => false,
                cons y ys => x == y && events_be xs ys
            }
    }

// ==================== single bytes ====================

#[test]
def test_printable_char : Bool :=
    events_be (decoded_events "a") [Event.key (Key.char "a")]
    && decoded_leftover "a" == ""

#[test]
def test_enter_both_wires : Bool :=
    events_be (decoded_events "\r") [Event.key Key.enter]
    && events_be (decoded_events "\n") [Event.key Key.enter]

#[test]
def test_tab_and_backspace : Bool :=
    events_be (decoded_events "\t") [Event.key Key.tab]
    && events_be (decoded_events "\u{7f}") [Event.key Key.backspace]
    && events_be (decoded_events "\u{8}") [Event.key Key.backspace]

#[test]
def test_ctrl_bytes : Bool :=
    events_be (decoded_events "\u{1}") [Event.key (Key.ctrl "a")]
    && events_be (decoded_events "\u{3}") [Event.key (Key.ctrl "c")]
    && events_be (decoded_events "\u{1a}") [Event.key (Key.ctrl "z")]

#[test]
def test_nul_dropped : Bool :=
    events_be (decoded_events "\u{0}") []

#[test]
def test_utf8_char : Bool :=
    events_be (decoded_events "\u{e9}") [Event.key (Key.char "\u{e9}")]
    && events_be (decoded_events "\u{20ac}") [Event.key (Key.char "\u{20ac}")]

#[test]
def test_batch_of_plain_keys : Bool :=
    events_be (decoded_events "ab\t") [
        Event.key (Key.char "a"),
        Event.key (Key.char "b"),
        Event.key Key.tab
    ]

#[test]
def test_utf8_in_a_batch : Bool :=
    events_be (decoded_events "a\u{20ac}\t") [
        Event.key (Key.char "a"),
        Event.key (Key.char "\u{20ac}"),
        Event.key Key.tab
    ]

// ==================== escape sequences ====================

#[test]
def test_arrows : Bool :=
    events_be (decoded_events "\u{1b}[A") [Event.key Key.up]
    && events_be (decoded_events "\u{1b}[B") [Event.key Key.down]
    && events_be (decoded_events "\u{1b}[C") [Event.key Key.right]
    && events_be (decoded_events "\u{1b}[D") [Event.key Key.left]

#[test]
def test_home_end : Bool :=
    events_be (decoded_events "\u{1b}[H") [Event.key Key.home]
    && events_be (decoded_events "\u{1b}[F") [Event.key Key.end]

#[test]
def test_tilde_keypad : Bool :=
    events_be (decoded_events "\u{1b}[1~") [Event.key Key.home]
    && events_be (decoded_events "\u{1b}[2~") [Event.key Key.insert]
    && events_be (decoded_events "\u{1b}[3~") [Event.key Key.delete]
    && events_be (decoded_events "\u{1b}[4~") [Event.key Key.end]
    && events_be (decoded_events "\u{1b}[5~") [Event.key Key.page_up]
    && events_be (decoded_events "\u{1b}[6~") [Event.key Key.page_down]
    && events_be (decoded_events "\u{1b}[7~") [Event.key Key.home]
    && events_be (decoded_events "\u{1b}[8~") [Event.key Key.end]

#[test]
def test_tilde_function_keys : Bool :=
    events_be (decoded_events "\u{1b}[11~") [Event.key (Key.function_key 1)]
    && events_be (decoded_events "\u{1b}[15~") [Event.key (Key.function_key 5)]
    && events_be (decoded_events "\u{1b}[17~") [Event.key (Key.function_key 6)]
    && events_be (decoded_events "\u{1b}[21~") [Event.key (Key.function_key 10)]
    && events_be (decoded_events "\u{1b}[23~") [Event.key (Key.function_key 11)]
    && events_be (decoded_events "\u{1b}[24~") [Event.key (Key.function_key 12)]

#[test]
def test_ss3_function_keys : Bool :=
    events_be (decoded_events "\u{1b}OP") [Event.key (Key.function_key 1)]
    && events_be (decoded_events "\u{1b}OQ") [Event.key (Key.function_key 2)]
    && events_be (decoded_events "\u{1b}OR") [Event.key (Key.function_key 3)]
    && events_be (decoded_events "\u{1b}OS") [Event.key (Key.function_key 4)]

#[test]
def test_ss3_home_end : Bool :=
    events_be (decoded_events "\u{1b}OH") [Event.key Key.home]
    && events_be (decoded_events "\u{1b}OF") [Event.key Key.end]

#[test]
def test_modifier_params_ignored : Bool :=
    events_be (decoded_events "\u{1b}[1;5A") [Event.key Key.up]
    && events_be (decoded_events "\u{1b}[5;5~") [Event.key Key.page_up]

/// Was the "kitty `u` reports are dropped" pin. They are DECODED now
/// (see the CSI u section), so a `u` sequence is no longer unknown --
/// `CSI 98;5u` is Ctrl+B, the same event `\u{2}` gives. A final no
/// handler names is still consumed and dropped, never stalled on.
#[test]
def test_unknown_sequence_dropped : Bool :=
    events_be (decoded_events "\u{1b}[98;5u") [Event.key (Key.ctrl "b")]
    && events_be (decoded_events "\u{1b}[1;2X") []
    && decoded_leftover "\u{1b}[1;2X" == ""

#[test]
def test_alt_char : Bool :=
    events_be (decoded_events "\u{1b}a") [Event.key (Key.alt "a")]

// ==================== CSI u (the kitty keyboard protocol) ====================
//
// `CSI code ; mods u` is what makes Ctrl+Enter (`13;5`) distinguishable
// from Enter (`13`) at all: on the legacy wire both are the byte `\r`.
// The weaver input's Ctrl+Enter-to-newline binding depends on these.

#[test]
def test_csi_u_enter_and_ctrl_enter_differ : Bool :=
    events_be (decoded_events "\u{1b}[13u") [Event.key Key.enter]
    && events_be (decoded_events "\u{1b}[13;5u") [Event.key (Key.ctrl "\r")]

/// Shift+Enter (`13;2`) is Shift+Enter -- NOT plain Enter. This is the
/// one key whose shift cannot be folded into a code point (shift+Enter is
/// the same `\r` as Enter), so the decoder has to carry the modifier or
/// the app can never offer "newline, do not submit".
#[test]
def test_csi_u_shift_enter : Bool :=
    events_be (decoded_events "\u{1b}[13;2u") [Event.key (Key.shift Key.enter)]
    // Every Enter spelling carries it, like the plain-modifier cases.
    && events_be (decoded_events "\u{1b}[10;2u") [Event.key (Key.shift Key.enter)]
    && events_be (decoded_events "\u{1b}[57414;2u") [Event.key (Key.shift Key.enter)]

/// Ctrl outranks Shift, and Shift outranks nothing: the precedence is
/// Ctrl, then Alt, then Shift, then the bare key.
#[test]
def test_csi_u_ctrl_shift_enter_prefers_ctrl : Bool :=
    events_be (decoded_events "\u{1b}[13;6u") [Event.key (Key.ctrl "\r")]
    && events_be (decoded_events "\u{1b}[13;4u") [Event.key (Key.alt "\r")]

/// Shift is still folded into ordinary characters: only Enter grows a
/// shift form.
#[test]
def test_csi_u_shift_does_not_wrap_characters : Bool :=
    events_be (decoded_events "\u{1b}[97;2u") [Event.key (Key.char "a")]

#[test]
def test_csi_u_enter_spellings : Bool :=
    // LF and the keypad's Enter are the same key to every consumer.
    events_be (decoded_events "\u{1b}[10u") [Event.key Key.enter]
    && events_be (decoded_events "\u{1b}[57414u") [Event.key Key.enter]
    && events_be (decoded_events "\u{1b}[57414;5u") [Event.key (Key.ctrl "\r")]

#[test]
def test_csi_u_letters_and_modifiers : Bool :=
    events_be (decoded_events "\u{1b}[97u") [Event.key (Key.char "a")]
    && events_be (decoded_events "\u{1b}[65u") [Event.key (Key.char "A")]
    && events_be (decoded_events "\u{1b}[97;5u") [Event.key (Key.ctrl "a")]
    && events_be (decoded_events "\u{1b}[97;3u") [Event.key (Key.alt "a")]

/// Ctrl+Alt is parameter 7 (ctrl bit 4 | alt bit 2, plus the wire's
/// one). Ctrl wins the `Key` shape: none spells both, and Ctrl is what an
/// app binds.
#[test]
def test_csi_u_ctrl_alt_reports_ctrl : Bool :=
    events_be (decoded_events "\u{1b}[97;7u") [Event.key (Key.ctrl "a")]

/// Super (bit 8, parameter 9) has no `Key` shape; the key itself still
/// arrives rather than being dropped.
#[test]
def test_csi_u_super_is_ignored : Bool :=
    events_be (decoded_events "\u{1b}[97;9u") [Event.key (Key.char "a")]

/// Shift is already in the code point, so the bit is redundant on a
/// character -- but it must not swallow the key either.
#[test]
def test_csi_u_shift_alone_keeps_the_character : Bool :=
    events_be (decoded_events "\u{1b}[97;2u") [Event.key (Key.char "a")]
    && events_be (decoded_events "\u{1b}[65;2u") [Event.key (Key.char "A")]

#[test]
def test_csi_u_named_keys : Bool :=
    events_be (decoded_events "\u{1b}[9u") [Event.key Key.tab]
    && events_be (decoded_events "\u{1b}[27u") [Event.key Key.escape]
    && events_be (decoded_events "\u{1b}[127u") [Event.key Key.backspace]

/// A multi-byte code point: `æ` is U+00E6, two UTF-8 bytes.
#[test]
def test_csi_u_multibyte_code_point : Bool :=
    events_be (decoded_events "\u{1b}[230u") [Event.key (Key.char "\u{e6}")]
    && events_be (decoded_events "\u{1b}[229;5u") [Event.key (Key.ctrl "\u{e5}")]

/// The protocol's later fields (`code:alternates;mods:event;text`) must
/// not leak into the key stream, and a release (event type 3) is still
/// the key -- the app never asks for releases, so it must not drop one.
#[test]
def test_csi_u_extra_fields_are_read_past : Bool :=
    events_be (decoded_events "\u{1b}[97:65;5u") [Event.key (Key.ctrl "a")]
    && events_be (decoded_events "\u{1b}[97;1:3u") [Event.key (Key.char "a")]
    && events_be (decoded_events "\u{1b}[13;5:2;13u") [Event.key (Key.ctrl "\r")]
    && events_be (decoded_events "\u{1b}[97:65;5:1u") [Event.key (Key.ctrl "a")]

/// The mode push/pop this app sends (`CSI > 1 u` / `CSI < u`) must be
/// consumed, not decoded as keys -- otherwise enabling the protocol would
/// type `>1` into the input box on every start.
#[test]
def test_keyboard_protocol_push_and_pop_are_consumed : Bool :=
    events_be (decoded_events "\u{1b}[>1u") []
    && events_be (decoded_events "\u{1b}[<u") []
    && decoded_leftover "\u{1b}[>1u" == ""
    && decoded_leftover "\u{1b}[<u" == ""

/// A bare `ESC [ u` (no code) names nothing; it is consumed, not stalled
/// on, so the reader cannot loop on it.
#[test]
def test_csi_u_with_no_code_is_dropped : Bool :=
    events_be (decoded_events "\u{1b}[u") []
    && decoded_leftover "\u{1b}[u" == ""

/// An incomplete `CSI u` is still a leftover: the code may be arriving in
/// the next chunk.
#[test]
def test_incomplete_csi_u_is_a_leftover : Bool :=
    decoded_leftover "\u{1b}[13;" == "\u{1b}[13;"

#[test]
def test_esc_esc_emits_one_escape : Bool :=
    events_be (decoded_events "\u{1b}\u{1b}") [Event.key Key.escape]

// ==================== leftover: incomplete sequences ====================

#[test]
def test_lone_trailing_esc_kept : Bool :=
    events_be (decoded_events "\u{1b}") []
    && decoded_leftover "\u{1b}" == "\u{1b}"

#[test]
def test_partial_csi_kept_whole : Bool :=
    events_be (decoded_events "\u{1b}[") []
    && decoded_leftover "\u{1b}[" == "\u{1b}["
    && events_be (decoded_events "\u{1b}[<0;1") []
    && decoded_leftover "\u{1b}[<0;1" == "\u{1b}[<0;1"

#[test]
def test_partial_ss3_kept_whole : Bool :=
    events_be (decoded_events "\u{1b}O") []
    && decoded_leftover "\u{1b}O" == "\u{1b}O"

#[test]
def test_split_sequence_completes_next_call : Bool :=
    // First chunk leaves the whole prefix; the reader prepends it to
    // the next chunk and the sequence decodes as one.
    let left := decoded_leftover "\u{1b}[<0;1" in
    match Input.decode (left ++ ";2M") {
        Pair.pair evs _ => events_be evs [Event.mouse (MouseEvent.press MouseButton.left 1 0)]
    }

#[test]
def test_pending_escape_recognition : Bool :=
    Input.pending_escape "\u{1b}"
    && Bool.not (Input.pending_escape "\u{1b}[")
    && Bool.not (Input.pending_escape "")

// ==================== SGR mouse ====================

#[test]
def test_mouse_press : Bool :=
    // ESC [ < 0 ; 10 ; 5 M = left press, 1-based (col 10, row 5)
    events_be (decoded_events "\u{1b}[<0;10;5M") [
        Event.mouse (MouseEvent.press MouseButton.left 4 9)
    ]

#[test]
def test_mouse_release : Bool :=
    events_be (decoded_events "\u{1b}[<2;3;4m") [
        Event.mouse (MouseEvent.release MouseButton.right 3 2)
    ]

#[test]
def test_mouse_drag : Bool :=
    events_be (decoded_events "\u{1b}[<32;8;2M") [
        Event.mouse (MouseEvent.drag MouseButton.left 1 7)
    ]

#[test]
def test_mouse_middle_press : Bool :=
    events_be (decoded_events "\u{1b}[<1;1;1M") [
        Event.mouse (MouseEvent.press MouseButton.middle 0 0)
    ]

#[test]
def test_mouse_wheel : Bool :=
    events_be (decoded_events "\u{1b}[<64;80;24M") [
        Event.mouse (MouseEvent.scroll_up 23 79)
    ]
    && events_be (decoded_events "\u{1b}[<65;80;24M") [
        Event.mouse (MouseEvent.scroll_down 23 79)
    ]

#[test]
def test_mixed_batch : Bool :=
    events_be (decoded_events "a\u{1b}[D\u{1b}[<0;5;5M") [
        Event.key (Key.char "a"),
        Event.key Key.left,
        Event.mouse (MouseEvent.press MouseButton.left 4 4)
    ]

// ==================== bracketed paste ====================

#[test]
def test_paste_in_one_buffer : Bool :=
    events_be (decoded_events "\u{1b}[200~hello\u{1b}[201~") [Event.paste "hello"]

#[test]
def test_focus_in_report : Bool :=
    events_be (decoded_events "\u{1b}[I") [Event.focus_in]

#[test]
def test_focus_out_report : Bool :=
    events_be (decoded_events "\u{1b}[O") [Event.focus_out]

/// A focus report between keys and beside a mouse report.
#[test]
def test_focus_report_among_other_input : Bool :=
    events_be (decoded_events "a\u{1b}[O\u{1b}[<0;3;2Mb\u{1b}[I")
        [Event.key (Key.char "a"), Event.focus_out, Event.mouse (MouseEvent.press MouseButton.left 1 2), Event.key (Key.char "b"), Event.focus_in]

/// `ESC [ 1 O` is not a focus report (only the bare form is).
#[test]
def test_focus_letter_with_params_is_dropped : Bool :=
    events_be (decoded_events "\u{1b}[1O") List.empty

#[test]
def test_empty_paste : Bool :=
    events_be (decoded_events "\u{1b}[200~\u{1b}[201~") [Event.paste ""]

#[test]
def test_paste_content_is_literal : Bool :=
    events_be (decoded_events "\u{1b}[200~a\n\tb\u{1b}[A\u{1b}[201~") [Event.paste "a\n\tb\u{1b}[A"]

#[test]
def test_keys_around_a_paste : Bool :=
    events_be (decoded_events "x\u{1b}[200~hi\u{1b}[201~y")
        [Event.key (Key.char "x"), Event.paste "hi", Event.key (Key.char "y")]

#[test]
def test_incomplete_paste_is_the_whole_leftover : Bool :=
    let buf := "\u{1b}[200~half" in
    List.length (decoded_events buf) == 0 && decoded_leftover buf == buf

#[test]
def test_paste_split_across_calls : Bool :=
    let first := "\u{1b}[200~hal" in
    let rest := String.concat (decoded_leftover first) "lo\u{1b}[201~" in
    events_be (decoded_events rest) [Event.paste "hallo"]

#[test]
def test_pending_escape_false_during_a_paste : Bool :=
    Bool.not (Input.pending_escape (decoded_leftover "\u{1b}[200~\u{1b}"))
        && Bool.not (Input.pending_escape (decoded_leftover "\u{1b}[20"))

#[test]
def test_lone_escape_before_a_paste_makes_progress : Bool :=
    events_be (decoded_events "a\u{1b}\u{1b}[200~hi\u{1b}[201~")
        [Event.key (Key.char "a"), Event.key Key.escape, Event.paste "hi"]
    && decoded_leftover "a\u{1b}\u{1b}[200~hi\u{1b}[201~" == ""

// ── the reader's paste state machine (one chunk at a time) ─────────────

#[partial]
def chars_from (s : String) (i : I64) : List String :=
    if Bool.not (i < String.length s) then List.empty
    else List.cons (String.slice s i 1) (chars_from s (i + 1))

#[partial]
def feed_all (r : InputReader) (bytes : List String) (evs : List Event) : Pair (List Event) InputReader :=
    match bytes {
        List.empty => Pair.pair evs r,
        List.cons b rest => match Input.step r evs b {
            Pair.pair evs2 r2 => feed_all r2 rest evs2,
        },
    }

#[test]
def test_reader_paste_one_byte_at_a_time : Bool :=
    let out := feed_all (input_reader 24 80) (chars_from "\u{1b}[200~hello\u{1b}[201~" 0) List.empty in
    match out {
        Pair.pair evs r2 => events_be evs [Event.paste "hello"] && Bool.not (Input.pasting r2),
    }

def paste_is (e : Event) (want : String) : Bool :=
    match e {
        Event.paste t => t == want,
        _ => false,
    }

def only_paste_is (evs : List Event) (want : String) : Bool :=
    match evs {
        List.empty => false,
        List.cons e rest => match rest {
            List.empty => paste_is e want,
            _ => false,
        },
    }

def paste_len_of (e : Event) : I64 :=
    match e {
        Event.paste t => String.length t,
        _ => 0 - 1,
    }

def only_paste_len (evs : List Event) : I64 :=
    match evs {
        List.empty => 0 - 1,
        List.cons e rest => match rest {
            List.empty => paste_len_of e,
            _ => 0 - 1,
        },
    }

def finish_split (r : InputReader) (evs : List Event) : Bool :=
    match feed_all r (chars_from "1~" 0) evs {
        Pair.pair evs2 r2 => Bool.and (only_paste_is evs2 "hi") (Bool.not (Input.pasting r2)),
    }

#[test]
def test_reader_paste_terminator_split_across_drains : Bool :=
    let first := feed_all (input_reader 24 80) (chars_from "\u{1b}[200~hi\u{1b}[20" 0) List.empty in
    match first {
        Pair.pair evs r2 =>
            Bool.and (List.length evs == 0) (Bool.and (Input.pasting r2) (finish_split r2 evs)),
    }

#[test]
def test_reader_key_after_a_paste : Bool :=
    let out := feed_all (input_reader 24 80) (chars_from "\u{1b}[200~hi\u{1b}[201~x" 0) List.empty in
    match out {
        Pair.pair evs _ => events_be evs [Event.paste "hi", Event.key (Key.char "x")],
    }

#[test]
def test_reader_cap_flushes_an_unterminated_paste : Bool :=
    let ps : PasteState := { chunks := ["zzzzzzzzzz"], tail := "zzzzzz", size := Input.paste_cap - 1 } in
    let r0 : InputReader := input_reader 24 80 in
    let r : InputReader := { r0 with paste := Option.some ps } in
    match Input.step r List.empty "z" {
        Pair.pair evs r2 =>
            Bool.and (List.length evs == 1) (Bool.and (Input.pasting r2) (only_paste_len evs == 11)),
    }

#[test]
def test_mouse_shift_drag_is_a_left_drag : Bool :=
    // 32 (motion) + 4 (shift) = 36: the modifier is stripped.
    events_be (decoded_events "\u{1b}[<36;8;2M") [
        Event.mouse (MouseEvent.drag MouseButton.left 1 7)
    ]

#[test]
def test_mouse_shift_wheel_still_scrolls : Bool :=
    // 64 (wheel) + 4 (shift) = 68.
    events_be (decoded_events "\u{1b}[<68;10;5M") [
        Event.mouse (MouseEvent.scroll_up 4 9)
    ]

#[test]
def test_mouse_ctrl_press_is_still_a_press : Bool :=
    // 16 (ctrl) + 0 (left) = 16.
    events_be (decoded_events "\u{1b}[<16;10;5M") [
        Event.mouse (MouseEvent.press MouseButton.left 4 9)
    ]

#[test]
def test_mouse_no_button_motion_is_dropped : Bool :=
    events_be (decoded_events "\u{1b}[<35;10;5M") []

#[test]
def test_mouse_modified_release_masks_the_button : Bool :=
    // 4 (shift) + 0 (left), `m` final.
    events_be (decoded_events "\u{1b}[<4;3;4m") [
        Event.mouse (MouseEvent.release MouseButton.left 3 2)
    ]
