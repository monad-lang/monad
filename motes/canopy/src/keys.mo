/// Portable key names, and what each one means to a text field.
///
/// A shell decodes a platform key event into a portable name (`"Enter"`, `"Tab"`,
/// `"Backspace"`, `"a"`), which is `canopy::types::Event.key_down`'s contract. This
/// module is the other half: the name -> edit mapping, in one place, so a text
/// field, a list and a future shortcut table all agree on what `"Home"` is called.
///
/// ## Why names and not keycodes
///
/// The naming scheme is the browser's (`KeyboardEvent.key`), which is also what
/// `web_event` already produces, so a `canopy_web` shell (Phase 7) needs no
/// translation table of its own. A shell maps its own platform's constants onto
/// these names once, at the event boundary.
///
/// ## Two kinds of key
///
/// A **named** key (`"Backspace"`, `"ArrowLeft"`) is spelled out and matched
/// exactly. A **character** key is a one-character string -- `"a"`, `"7"`, `"ä"` --
/// and is what a text field inserts. `is_text_key` is the test, and it deliberately
/// rejects the named keys: `"Tab"` is four characters and must not be typed.
use lib::input {
    backspace, delete_forward, extend, insert, move, select_all, to_end,
    to_start, Field,
}
use lib::types {Event, Modifiers}

// ═══ The names ═══

pub def key_backspace : String := "Backspace"
pub def key_delete : String := "Delete"
pub def key_enter : String := "Enter"
pub def key_escape : String := "Escape"
pub def key_tab : String := "Tab"
pub def key_left : String := "ArrowLeft"
pub def key_right : String := "ArrowRight"
pub def key_up : String := "ArrowUp"
pub def key_down : String := "ArrowDown"
pub def key_home : String := "Home"
pub def key_end : String := "End"

/// The byte length of `s`'s first character, or 0 for the empty string.
///
/// The same lead-byte table `input.mo` uses; stated again rather than imported
/// because a one-line predicate reading better than a cross-module call is the
/// right trade for a function every key event runs.
def lead_width (s : String) : I64 :=
    match String.get s 0i64 {
        Option.none => 0i64,
        Option.some b =>
            let n : I64 := U8.to_i64 b in
            if I64.lt n 128i64
            then 1i64
            else if n < 224i64
            then 2i64
            else if n < 240i64
            then 3i64
            else if n < 248i64
            then 4i64
            else 1i64,
    }

/// Whether `key` is exactly one UTF-8 CHARACTER -- what a text field inserts.
///
/// One character, not one byte: `"ä"` is two bytes and is still a character key,
/// while `"Tab"` is three bytes and a NAME, which must not be typed into a field.
/// The test is "the whole string is its own first character".
pub def is_one_char (key : String) : Bool :=
    let n : I64 := String.length key in
    I64.gt n 0i64 && I64.beq n (lead_width key)

// ═══ The mapping ═══

/// The field after `key` was pressed with `mods`.
///
/// This is the whole keyboard contract of a text field in one function, which is
/// what makes it testable: a test feeds a list of `(key, mods)` pairs and asserts
/// the value and the caret, with no window anywhere.
///
/// A key this does not consume leaves the field untouched. That matters -- the
/// caller folds the messages, so a `None` here means "not mine" rather than "no
/// change", and a Tab can then move focus instead of being swallowed.
pub def handle_key (f : Field) (key : String) (mods : Modifiers) : Field :=
    if String.beq key key_backspace
    then backspace f
    else if String.beq key key_delete
    then delete_forward f
    else if String.beq key key_left
    then if mods.shift then extend f (-1i64) else move f (-1i64)
    else if String.beq key key_right
    then if mods.shift then extend f 1i64 else move f 1i64
    else if String.beq key key_home
    then to_start f
    else if String.beq key key_end
    then to_end f
    else if String.beq key key_enter
    then f
    else if Modifiers.primary mods && String.beq key "a"
    then select_all f
    else if is_one_char key && Bool.not (Modifiers.primary mods)
    then insert f key
    else f

/// Whether `handle_key` would consume `key`, with no side effects. A field can
/// ask before it claims an event, so Tab is not swallowed.
pub def consumes (key : String) (mods : Modifiers) : Bool :=
    String.beq key key_backspace
        || String.beq key key_delete
        || String.beq key key_left
        || String.beq key key_right
        || String.beq key key_up
        || String.beq key key_down
        || String.beq key key_home
        || String.beq key key_end
        // Enter, Space and Escape are not text edits, but the RUNTIME claims
        // them: Enter/Space activate the focused widget and Escape releases
        // focus (`event.unclaimed_key`). They are listed here because this
        // predicate is what `route_key` asks before it does anything at all, so
        // a key missing from it never reaches the activation rules -- which is
        // exactly the bug that made Enter and the up/down arrows no-ops twice
        // over: once in the key table's spelling, once here.
        || String.beq key key_enter
        || String.beq key key_escape
        || String.beq key "Space"
        || (Modifiers.primary mods && is_shortcut_letter key)
        || (Modifiers.primary mods && String.beq key "a")
        || (is_one_char key && Bool.not (Modifiers.primary mods))

// ═══ Clipboard shortcuts ═══
//
// Cmd/Ctrl-C, -X, -V and -A are not keys a text field should receive as TEXT, and
// they are also not ordinary key events: a copy and a paste cross the system
// clipboard, which a pure `handle_key` cannot touch. So the mapping splits in two:
//
//   * `handle_key` CLAIMS the chord (via `is_shortcut_letter`), so the letter is
//     never typed into the field, and `a` performs Select All as an ordinary edit;
//   * `shortcut_of` NAMES the chord, so a shell can synthesise the `Event` the
//     router understands.
//
// Two spellings live here because two platforms deliver them differently: a browser
// fires `copy`/`cut`/`paste` events (so `canopy_web` maps those straight to
// `Event.copy` and friends), while SDL reports only a keystroke (so
// `canopy_desktop` calls `shortcut_of`). Keeping the name in the pure layer is what
// makes the SDL half a three-line dispatch, and what lets a test assert the chord
// table without a window.

/// The chord names `shortcut_of` answers.
///
/// Strings rather than an `Event`, because a PASTE is not expressible without the
/// clipboard's text -- the shell has to read it first -- so an `Event` here would
/// have to carry a placeholder that every caller then had to remember to replace.
/// `chord_*` names what the user ASKED FOR; the shell turns that into an event.
pub def chord_copy : String := "copy"
pub def chord_cut : String := "cut"
pub def chord_paste : String := "paste"

/// The letters a primary modifier turns into a clipboard shortcut.
///
/// Select-all is NOT among them: `a` reaches `handle_key` as an ordinary edit (it sets
/// the caret and the anchor), so `consumes` names it separately below. Listing it here
/// would make `shortcut_of` claim it too, and the two would disagree about what the
/// chord means.
def is_shortcut_letter (key : String) : Bool :=
    String.beq key "c" || String.beq key "x" || String.beq key "v"

/// The clipboard chord a primary-modified key press means, or `Option.none`.
///
/// `a` is deliberately absent: Select All is an EDIT with no clipboard involved, so
/// it goes through `handle_key` and would only be duplicated here.
pub def shortcut_of (key : String) (mods : Modifiers) : Option String :=
    if Bool.not (Modifiers.primary mods)
    then Option.none
    else if String.beq key "c"
    then Option.some chord_copy
    else if String.beq key "x"
    then Option.some chord_cut
    else if String.beq key "v"
    then Option.some chord_paste
    else Option.none
