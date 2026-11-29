// The text-editing state machine, key by key.
//
// A text field is the widget whose behaviour is least visible from its type, so
// this is the file with the most cases. Each one is a key press and the value and
// caret it leaves behind -- no window, no keyboard, no clock, which is what makes
// "Backspace over a selection" a one-line assertion.
//
// The multi-byte cases are the reason `input.mo` walks boundaries rather than
// bytes: a caret that lands mid-character shows up as a broken glyph in the next
// frame and nothing else, so it has to be pinned here.
use lib::input {
    Field, Field.caret, Field.has_selection, Field.of_state, Field.of_value,
    Field.selection, Field.value, advance, backspace, char_count, delete_forward,
    delete_selection, extend, insert, move, next_boundary, prev_boundary, select_all,
    snap_back, to_end, to_start, utf8_width, caret_at_x, text_offset,
}
use canopy_layout {TextMetrics}
use lib::keys {
    consumes, handle_key, is_one_char, key_backspace, key_delete, key_end, key_home,
    key_left, key_right,
}
use lib::types {Modifiers}
use lib::widget {WidgetState, WidgetState.with_caret}

/// No modifiers.
/// The idle modifier state. Named `mods_none`, not `none`: a local `none`
/// shadows the prelude's `Option.none` on the bootstrap host, which then
/// reports `type mismatch: (Option _) vs. Modifiers` at every call site.
def mods_none : Modifiers := Modifiers.none

/// Shift held.
def shift : Modifiers := { Modifiers.none with shift := true }

/// The primary shortcut modifier (Cmd on macOS, Ctrl elsewhere).
def primary : Modifiers := { Modifiers.none with logo := true }

/// `f`'s value and caret, as one comparable pair of strings.
def caret_str (f : Field) : String := I64.to_string (Field.caret f)

/// "value|caret", so a failure names both.
def show (f : Field) : String :=
    String.concat (String.concat (Field.value f) "|") (caret_str f)

/// A field over `value` with the caret at `at` and the anchor at `anchor`.
def at (value : String) (caret : I64) (anchor : I64) : Field :=
    Field.of_state value (WidgetState.with_caret WidgetState.initial caret anchor)

// ═══ UTF-8 boundaries ═══

#[test]
def test_a_lead_byte_reports_its_character_width : Bool :=
    // "é" is 0xC3 0xA9: a two-byte sequence.
    I64.beq (utf8_width 0u8) 1i64
        && I64.beq (utf8_width 0xC3u8) 2i64
        && I64.beq (utf8_width 0xE2u8) 3i64
        && I64.beq (utf8_width 0xF0u8) 4i64

#[test]
def test_next_boundary_steps_over_a_whole_character : Bool :=
    // "aé": the second character starts at 1 and ends at 3, so a caret at 1 is on
    // a boundary and one at 2 is not.
    I64.beq (next_boundary "aé" 1i64 3i64) 3i64

#[test]
def test_prev_boundary_steps_back_over_a_whole_character : Bool :=
    I64.beq (prev_boundary "aé" 3i64) 1i64

#[test]
def test_a_caret_mid_character_snaps_back_to_a_boundary : Bool :=
    // What a click that landed inside a glyph becomes.
    I64.beq (snap_back "aé" 2i64) 1i64 && I64.beq (snap_back "aé" 3i64) 3i64

#[test]
def test_boundaries_at_the_ends_stay_at_the_ends : Bool :=
    I64.beq (next_boundary "abc" 3i64 3i64) 3i64
        && I64.beq (prev_boundary "abc" 0i64) 0i64
        && I64.beq (next_boundary "" 0i64 0i64) 0i64

#[test]
def test_char_count_counts_characters_not_bytes : Bool :=
    // "aé✓" is 1 + 2 + 3 bytes and three characters.
    I64.beq (String.length "aé✓") 6i64 && I64.beq (char_count "aé✓") 3i64

#[test]
def test_advance_walks_characters_in_both_directions : Bool :=
    // "aé✓" occupies bytes 0 | 1-2 | 3-5. Two characters right from 0 is 3 (the
    // start of "✓"); two LEFT from the end (6) is 1 (the start of "é"), because
    // the first step lands on 3 and the second walks back over the two bytes of
    // "é". Both ends of every step are boundaries, which is the point.
    I64.beq (advance "aé✓" 0i64 2i64) 3i64
        && I64.beq (advance "aé✓" 6i64 (-2i64)) 1i64
        && I64.beq (advance "aé✓" 6i64 (-1i64)) 3i64
        && I64.beq (advance "abc" 1i64 99i64) 3i64
        && I64.beq (advance "abc" 1i64 (-99i64)) 0i64

// ═══ Insertion ═══

#[test]
def test_typing_inserts_at_the_caret : Bool :=
    let f : Field := at "ac" 1i64 1i64 in
    String.beq (show (insert f "b")) "abc|2"

#[test]
def test_typing_over_a_selection_replaces_it : Bool :=
    // The selection is "bc"; typing "X" leaves "aX".
    let f : Field := at "abc" 3i64 1i64 in
    String.beq (show (insert f "X")) "aX|2"

#[test]
def test_typing_a_multi_byte_character_lands_the_caret_after_it : Bool :=
    // The caret advances by the character's BYTE length, so the next glyph draws
    // whole rather than shifted into the middle of a sequence.
    let f : Field := at "ab" 1i64 1i64 in
    String.beq (show (insert f "é")) "aéb|3"

// ═══ Deletion ═══

#[test]
def test_backspace_deletes_the_character_before_the_caret : Bool :=
    let f : Field := at "abc" 2i64 2i64 in
    String.beq (show (backspace f)) "ac|1"

#[test]
def test_backspace_deletes_a_whole_multi_byte_character : Bool :=
    // The bug this pins: a byte-wise backspace leaves a stray continuation byte,
    // which renders as a replacement character. "aé" is 3 bytes.
    let f : Field := at "aé" 3i64 3i64 in
    String.beq (show (backspace f)) "a|1"

#[test]
def test_backspace_on_a_selection_deletes_the_selection : Bool :=
    let f : Field := at "abcdef" 5i64 2i64 in
    String.beq (show (backspace f)) "abf|2"

#[test]
def test_backspace_at_the_start_changes_nothing : Bool :=
    let f : Field := at "abc" 0i64 0i64 in
    String.beq (show (backspace f)) "abc|0"

#[test]
def test_delete_removes_the_character_after_the_caret : Bool :=
    let f : Field := at "abc" 1i64 1i64 in
    String.beq (show (delete_forward f)) "ac|1"

#[test]
def test_delete_at_the_end_changes_nothing : Bool :=
    let f : Field := at "abc" 3i64 3i64 in
    String.beq (show (delete_forward f)) "abc|3"

#[test]
def test_delete_selection_keeps_the_caret_where_the_selection_started : Bool :=
    let f : Field := at "abcdef" 5i64 2i64 in
    String.beq (show (delete_selection f)) "abf|2"

// ═══ Motion ═══

#[test]
def test_moving_right_collapses_a_selection : Bool :=
    let f : Field := at "abc" 3i64 1i64 in
    String.beq (show (move f 1i64)) "abc|3"

#[test]
def test_moving_left_stops_at_the_start : Bool :=
    let f : Field := at "abc" 0i64 0i64 in
    String.beq (show (move f (-1i64))) "abc|0"

#[test]
def test_extending_selects_without_moving_the_anchor : Bool :=
    let f : Field := at "abc" 0i64 0i64 in
    let g : Field := extend f 2i64 in
    I64.beq (Field.caret g) 2i64 && String.beq (Field.selection g) "ab"

#[test]
def test_extending_backwards_still_reports_the_selection_in_order : Bool :=
    let f : Field := at "abcdef" 4i64 4i64 in
    let g : Field := extend f (-3i64) in
    I64.beq (Field.caret g) 1i64 && String.beq (Field.selection g) "bcd"

#[test]
def test_home_and_end_jump_to_the_ends : Bool :=
    let f : Field := at "héllo" 3i64 5i64 in
    String.beq (show (to_start f)) "héllo|0" && String.beq (show (to_end f)) "héllo|6"

#[test]
def test_select_all_covers_the_whole_value : Bool :=
    let f : Field := at "héllo" 2i64 2i64 in
    let g : Field := select_all f in
    String.beq (Field.selection g) "héllo" && Field.has_selection g

#[test]
def test_moving_over_multi_byte_text_steps_characters : Bool :=
    // "aé✓" is six bytes in three characters, so from the end: one step left is
    // 3, three steps left is 0, and no step ever lands inside a sequence.
    I64.beq (Field.caret (move (Field.of_value "aé✓") (-1i64))) 3i64
        && I64.beq (Field.caret (move (Field.of_value "aé✓") (-2i64))) 1i64
        && I64.beq (Field.caret (move (Field.of_value "aé✓") (-3i64))) 0i64

// ═══ The key mapping ═══

#[test]
def test_a_character_key_types_itself : Bool :=
    let f : Field := at "" 0i64 0i64 in
    String.beq (show (handle_key f "x" mods_none)) "x|1"

#[test]
def test_backspace_reaches_the_edit : Bool :=
    let f : Field := at "ab" 2i64 2i64 in
    String.beq (show (handle_key f key_backspace mods_none)) "a|1"

#[test]
def test_delete_reaches_the_edit : Bool :=
    let f : Field := at "ab" 0i64 0i64 in
    String.beq (show (handle_key f key_delete mods_none)) "b|0"

#[test]
def test_arrow_keys_move_and_shift_arrows_select : Bool :=
    let f : Field := at "abc" 1i64 1i64 in
    String.beq (show (handle_key f key_right mods_none)) "abc|2"
        && String.beq (show (handle_key f key_left shift)) "abc|0"

#[test]
def test_home_and_end_reach_the_edits : Bool :=
    let f : Field := at "abc" 1i64 1i64 in
    String.beq (show (handle_key f key_end mods_none)) "abc|3"
        && String.beq (show (handle_key f key_home mods_none)) "abc|0"

#[test]
def test_the_primary_modifier_and_a_selects_all : Bool :=
    let f : Field := at "abc" 1i64 1i64 in
    String.beq (Field.selection (handle_key f "a" primary)) "abc"

#[test]
def test_a_primary_shortcut_is_not_typed : Bool :=
    // Cmd-A selects; it must not insert an "a" as a side effect.
    let f : Field := at "" 0i64 0i64 in
    String.beq (Field.value (handle_key f "a" primary)) ""

#[test]
def test_enter_is_not_typed_into_a_field : Bool :=
    let f : Field := at "ab" 2i64 2i64 in
    String.beq (show (handle_key f "Enter" mods_none)) "ab|2"

#[test]
def test_tab_is_not_typed_and_is_not_claimed : Bool :=
    // A field that swallowed Tab could never be tabbed out of.
    let f : Field := at "ab" 2i64 2i64 in
    String.beq (Field.value (handle_key f "Tab" mods_none)) "ab"
        && Bool.not (consumes "Tab" mods_none)

#[test]
def test_a_one_character_test_accepts_multi_byte_characters : Bool :=
    is_one_char "a" && is_one_char "é" && is_one_char "✓"
        && Bool.not (is_one_char "Tab")
        && Bool.not (is_one_char "")

#[test]
def test_a_field_can_be_edited_through_a_whole_sentence : Bool :=
    // The end-to-end case: type a word, go home, insert, end, backspace.
    let start : Field := Field.of_value "" in
    let a : Field := insert start "h" in
    let b : Field := insert a "i" in
    let c : Field := to_start b in
    let d : Field := insert c ">" in
    let e : Field := to_end d in
    let f : Field := backspace e in
    String.beq (Field.value f) ">h" && I64.beq (Field.caret f) 2i64

// ═══ Pointer to caret ═══

def mono : TextMetrics := TextMetrics.monospace 8.0 16.0

#[test]
def test_a_click_maps_to_the_nearest_character_boundary : Bool :=
    // Each monospace character is exactly 8 px at 16 px, so boundaries are at
    // 0, 8, 16, 24. A click at 12 is the midpoint of the first and second; the
    // rule picks the earlier one on a tie.
    I64.beq (caret_at_x "abc" mono 16.0 0.0) 0i64
        && I64.beq (caret_at_x "abc" mono 16.0 12.0) 1i64
        && I64.beq (caret_at_x "abc" mono 16.0 13.0) 2i64
        && I64.beq (caret_at_x "abc" mono 16.0 100.0) 3i64

#[test]
def test_a_long_value_scrolls_so_its_caret_is_visible : Bool :=
    // Six characters at 8 px are 48 wide; a 16 px field must shift 32 px so the
    // caret at the end lands 16 px from the left with 4 px of air.
    F64.beq (text_offset "abcdef" mono 16.0 16.0 6i64) 32.0
        && F64.beq (text_offset "ab" mono 16.0 16.0 2i64) 0.0
