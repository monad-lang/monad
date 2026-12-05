// The dialogs ply's own modes are laid out as: the hover box and the confirm
// box, each built from a mode's `Copy` payload into a `tui` `DialogModel`.
//
// WHY THIS IS ITS OWN MODULE, and it is not a style choice. The builders were
// in `commands.mo`, and `view.mo` needs them to LAY OUT a dialog -- so `view`
// imported `commands` while `commands` imports `view`. The self-hosted compiler
// loads that cycle, but the Rust bootstrap host refuses it outright
// (`error: module cycle detected: ply.view`, once per file that reaches it), and
// `scripts/check-corpus.sh` -- CI's `Rust corpus check` -- is the gate that
// grades the host on this surface. A cycle that only one of the two compilers
// tolerates is a cycle: `codegen/src` and `lang/src` split their own hubs for
// the same reason.
//
// HERE BOTH SIDES CAN REACH IT WITHOUT KNOWING EACH OTHER. `view.mo` renders the
// box, `commands.mo` steps it, and neither imports the other for this. The rule
// the whole phase rested on is unchanged: the MODE carries plain `Copy` values,
// and the component is REBUILT from them each frame -- a `DialogModel` stored in
// `Mode` would duplicate its `InputState` and alias one buffer.

use init::shared {Shared}
use lib::types {ConfirmKind}
use lib::keymap {Continuation, Continuation.keys_of, Continuation.command_of}
use tui::widgets::dialog
    {DialogModel, DialogOption, Dialog.make, Dialog.with_default}

// ── the confirm dialog ───────────────────────────────────────────────────

/// The dialog a `ConfirmKind` asks: `tui`'s modal, driven by `Dialog.step`.
///
/// A REAL DIALOG RATHER THAN A STATUS-LINE REFUSAL. `Space q` on a dirty buffer
/// used to say "unsaved changes; Space Q quits without saving" and do nothing
/// else -- honest, but it left the user to find `Space Q` in the docs. A
/// two-option dialog offers the discard and the cancel where the question is
/// asked, and the options' own shortcut keys (`d`, `q`) mean a user who knows
/// the answer need not arrow to it.
///
/// THE OPTION ORDER PUTS CANCEL FIRST ON PURPOSE: the highlighted default is
/// Escape/Enter-safe, so a stray Enter does not throw away a buffer.
pub def confirm_dialog (kind : ConfirmKind) (selected : I64) : DialogModel :=
    // THE KIND IS READ TWICE (its title and its body), and a payload-carrying
    // mode value is affine, so one handle serves both.
    let shared : Shared ConfirmKind := Shared.of kind in
    let options : List DialogOption :=
        List.cons (DialogOption.mk "cancel" "" "q" Option.none)
            (List.cons (DialogOption.mk "discard changes" "" "d" Option.none) List.empty) in
    let base : DialogModel :=
        Dialog.with_default
            (Dialog.make (confirm_title (Shared.get shared)) (confirm_body (Shared.get shared))
                List.empty options) selected in
    { base with footer := "↑/↓ select · Enter confirm · Esc cancel" }

/// The question's title, which is the whole point of the mode.
def confirm_title (kind : ConfirmKind) : String :=
    match kind {
        ConfirmKind.quit => "Unsaved changes"
    }

/// The row under the title: what the question is about.
def confirm_body (kind : ConfirmKind) : String :=
    match kind {
        ConfirmKind.quit => "Quitting would discard this buffer's changes."
    }

// ── the hover dialog ─────────────────────────────────────────────────────

/// The `tui` dialog a hover's answer is laid out and stepped as: the answer as
/// its body, one dismiss option, the stored scroll.
///
/// BUILT FROM THE MODE, NOT STORED IN IT -- see `Mode.hover`'s own note: the
/// payload is the answer and its scroll because a `DialogModel` is not safe to
/// duplicate, and this def is the one place those two become a component value
/// again.
///
/// THE ANSWER IS THE BODY, NOT THE TITLE. A signature plus a doc comment is
/// several lines and the body is the scrollable part; the title would be
/// truncated on one row. `Dialog.body_rows` wraps it and `Dialog.rows` windows
/// it, so an answer longer than the box scrolls with PgUp/PgDn instead of being
/// silently cut -- which is what the hand-rolled box did before this.
///
/// ONE OPTION, because the only thing a hover asks is "go away": Enter and
/// Escape both dismiss, and the option row is what makes the dialog's own
/// footer (`Enter confirm · Esc cancel`) true rather than decorative.
pub def hover_dialog (text : String) (scroll : I64) : DialogModel :=
    let options : List DialogOption :=
        List.cons (DialogOption.mk "dismiss" "" "q" Option.none) List.empty in
    let base : DialogModel :=
        Dialog.with_default (Dialog.make "hover" "" (dialog_lines text) options) 0 in
    { base with scroll := scroll }

/// `text` split on newlines -- the hover's body rows.
///
/// IT LIVES HERE RATHER THAN IN `view.mo`, where it started, because its only
/// caller is `hover_dialog` and importing `view` for it would put this module on
/// the very cycle it exists to break.
///
/// `String.split` RATHER THAN A BYTE WALK. The hand-rolled version was wrong
/// twice over: `String.slice` takes a LENGTH, not an end offset, so it kept
/// returning overlapping fragments; and the arithmetic in `slice`'s argument
/// position has its own lowering hazard. The prelude has the operation.
def dialog_lines (text : String) : List String :=
    String.split text "\n"

// ── the key guide (which-key) ─────────────────────────────────────────────
//
// WHAT THE BOX IS FOR: `Space`, `g`, `m` and `Ctrl-w` are prefixes, and a user
// who has forgotten what follows one of them currently has to read the docs or
// press a key and see. The guide answers "what can I type next?" without
// consuming a keystroke, from the bindings the editor actually has.
//
// ONE ROW PER CONTINUATION, as `keys   command`. The keys come first because
// that is what the user is about to type; the command name is what it does, and
// spelling out a prose description of each would be a second copy of the
// registry's `doc` strings that could drift from it.
//
// IT IS A `tui` DIALOG, so PgUp/PgDn scroll a long table and Enter/Escape
// dismiss it -- none of that is a row in ply's keymap.

/// The guide's box: the prefix as its title, one body row per continuation.
///
/// THE ROWS ARE PASSED IN rather than derived here. The binding table lives on
/// the `EditorState` and this module deliberately cannot see it -- `dialogs.mo`
/// is imported by both `view.mo` and `commands.mo` and must stay below them
/// both (see this file's header). So the caller resolves the continuations and
/// this def lays them out, which is also what lets a test drive it with a
/// hand-written table.
///
/// ONE OPTION, `dismiss`: the box asks nothing, and a dialog with no options
/// has no row to show the footer's promise on. `with_default` then makes that
/// option the highlight, so Enter and Escape mean the same thing.
pub def key_guide_dialog (from : String) (rows : List Continuation) (scroll : I64)
    : DialogModel :=
    let options : List DialogOption :=
        List.cons (DialogOption.mk "dismiss" "" "q" Option.none) List.empty in
    let base : DialogModel :=
        Dialog.with_default
            (Dialog.make (guide_title from) "" (guide_lines rows List.empty) options) 0 in
    { base with scroll := scroll }

/// The box's title: the prefix, then what the box is.
///
/// A PREFIX IS SPELLED FOR A HUMAN HERE, not by `keymap.mo`, because this def
/// receives an already-spelled string -- the caller knows which prefix it
/// opened, and deriving the wording from the keys again would be the second
/// spelling `keymap.mo`'s `ply_keys_name` exists to be the only one of.
def guide_title (from : String) : String :=
    String.concat "keys after " from

/// The body rows: one `keys   command` line per continuation, padded so the
/// commands line up in a column.
///
/// THE WIDTH IS THE LONGEST SPELLED REMAINDER, computed on the way in: a fixed
/// column would misalign `f` against `ctrl-alt-j`, and this table is short
/// enough that a second pass to measure it is free.
def guide_lines (rows : List Continuation) (acc : List String) : List String :=
    // THE ROWS ARE READ TWICE (the width pass, then the layout pass) and a
    // `List` is not `Copy`, so one handle serves both -- the same remedy the
    // rest of this mote uses.
    let shared : Shared (List Continuation) := Shared.of rows in
    let width : I64 := guide_width (Shared.get shared) 0 in
    guide_lines_go (Shared.get shared) width acc

/// The widest spelled remainder in `rows`.
#[terminating]
def guide_width (rows : List Continuation) (best : I64) : I64 :=
    match rows {
        List.empty => best,
        List.cons one rest =>
            let w : I64 := String.length (Continuation.keys_of one) in
            guide_width rest (if w > best then w else best)
    }

/// The rows, built right to left so the accumulator needs no reverse.
#[terminating]
def guide_lines_go (rows : List Continuation) (width : I64) (acc : List String)
    : List String :=
    match rows {
        List.empty => List.reverse acc,
        List.cons one rest =>
            let keys : String := Continuation.keys_of one in
            let pad : I64 := width - String.length keys in
            let line : String :=
                String.concat keys
                    (String.concat (guide_spaces (pad + 3)) (Continuation.command_of one)) in
            guide_lines_go rest width (List.cons line acc)
    }

/// `n` spaces. `String.repeat` is not in the prelude, and a guide column is a
/// few cells wide.
#[terminating]
def guide_spaces (n : I64) : String :=
    if Bool.not (n > 0) then "" else String.concat " " (guide_spaces (n - 1))
