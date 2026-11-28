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
use lib::types {Modifiers}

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
        || String.beq key key_home
        || String.beq key key_end
        || (Modifiers.primary mods && String.beq key "a")
        || (is_one_char key && Bool.not (Modifiers.primary mods))
