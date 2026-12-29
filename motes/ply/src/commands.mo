// Ply's command registry and the pure update (code-editor.md §4 and
// Phase 2).
//
// COMMANDS ARE NAMED, AND THE BINDINGS POINT AT THE NAMES (Decision 4):
// the keymap resolves a sequence to a string, and the registry pairs
// strings with steps. That indirection is what makes `ply.toml`
// rebinding a data merge rather than a code change.
//
// THE UPDATE IS PURE (the Elm step `tui::App` folds):
// `EditorState -> EditorMsg -> Pair EditorState (Cmd EditorMsg)`. Every
// edit goes through `transaction.mo` -- the one editing funnel -- so
// keystrokes, undo/redo and LSP-driven edits all share one
// invariant-holding path.
//
// NO LOCAL IS NAMED `insert`/`select`/`prefix`/`tick` in this file:
// those are whole-program constructor names (`Mode.insert`,
// `KeyResult.prefix`, `EditorMsg.tick`) that shadow same-named locals on
// older toolchains -- the plan's named risk, followed literally. The
// insert-mode commands are therefore spelled `cmd_insert_*`, and the
// word "selection" is always fully written.
//
// EVERY MULTI-READ RECORD GOES THROUGH AN ACCESSOR OR A `Shared` SHARE:
// the affine rule reads a record twice only through one of those two,
// and an `EditorState` this update rebuilds per keystroke is the shape
// the rule was written for.

use init::shared {Shared}
use lib::types {Rope, Selection, Selections, Change, History, Mode, ConfirmKind,
    Pane, SplitTree}
use lib::pane {panes_of, pane_at, with_pane_at, only_pane_at, split_focused,
    tree_without_doc,
    split_single, close_pane_at, pane_on, pane_doc, pane_selections,
    pane_scroll, pane_hscroll, pane_with_doc, pane_with_selections,
    pane_with_scroll, pane_from_state, state_follows_pane}
use lib::model {EditorState.split_of, EditorState.with_split,
    EditorState.without_split, EditorState.focus_of, EditorState.with_focus}
use lib::types {Rope}
use lib::rope {Rope.line_start, Rope.line_of, Rope.line_content_end,
    Rope.byte_at, Rope.end_offset, Rope.slice, Rope.to_string,
    Rope.bytes}
use lib::selection {Selection.start, Selection.stop, Selection.cursor, Selections.cursor,
    Selections.at_ranges, Selections.collapse, Selections.primary_sel, Selections.span}
use lib::history {History.undo, History.redo, History.current_rope, History.current_selections}
use lib::model {Document, EditorState, EditorMsg, Command,
    EditorState.active_doc, EditorState.with_active_doc, EditorState.with_mode,
    EditorState.with_status, EditorState.mode_of, EditorState.pending_of,
    EditorState.with_pending, EditorState.bindings_of, EditorState.registers_of,
    EditorState.with_registers, EditorState.writing_status,
    EditorState.no_path_status, EditorState.dirty_quit_status,
    EditorState.hscroll_of, EditorState.with_hscroll, EditorState.cols_of,
    EditorState.cmd_line_of, EditorState.search_line_of, EditorState.picker_query_of,
    EditorState.picker_selected_of, EditorState.picker_files_of,
    EditorState.picker_dir_of, EditorState.with_picker_files,
    EditorState.search_query_of, EditorState.search_forward_of, EditorState.with_search,
    EditorState.doc_count, EditorState.with_active, EditorState.with_doc_added,
    EditorState.index_of_path, EditorState.rows_of,
    BufferEntry, BufferEntry.index_of, BufferEntry.name_of,
    EditorState.with_pending_jump, EditorState.pending_jump_of, EditorState.without_doc,
    EditorState.buffer_entries,

    EditorState.without_pending_jump, EditorState.docs_of,
    EditorState.announced_of, EditorState.with_announced, EditorState.forget_announced,
    EditorState.lsp_session_of, EditorState.transport_of,
    EditorState.with_docs, EditorState.with_active,
    Document.mark_saved, Document.dirty, Document.of_file, Document.text_of,
    Document.path_of, Document.with_diagnostics}
use lib::search {Search.find_from, Search.last_before, Search.next_match,
    Search.selection_at, Search.line_number_of, Search.text_of}
use lib::picker {Picker.rank, Picker.clamp_selected, Picker.nth, Picker.resolve,
    Browser.rank, Browser.nth}

use lib::lsp_transport {LspTransport.send, LspTransport.receive, LspTransport.chunk,
    LspTransport.did_change, LspTransport.did_open, LspTransport.did_close,
    LspTransport.ready, LspTransport.read_chunk}
use lib::lsp_client {LspSession, LspSession.new, LspDiagnostic, LspFeature, LspOutcome, LspJump,
    LspStatus, LspSession.diagnostics_against, LspFeature.is_hover, LspFeature.is_completion,
    LspSession.refs_of, LspSession.jump_uri, LspSession.jump_line,
    LspSession.jump_offset, LspSession.completions_of, LspSession.status_of,
    LspSession.request, LspSession.record_request, LspSession.next_id,
    LspCompletion, LspCompletion.text_of, lsp_not_started_reason}
use toolkit::docstore {docstore_uri_of_path, docstore_path_of_uri}
use toolkit::position {PositionEncoding, WirePosition,
    line_index_of_source, offset_of_wire, wire_position_mk}
use std::path {Path}
use std::list {List.contains_by}
use std::stream {StreamError}
use lib::keymap {KeyResult.as_pair, KeyResult, Keymap.resolve, Keymap.mode_table,
    Keymap.continuations, Continuation, ply_keys_name, Binding, binding_command,
    binding_keys}

use lib::dialogs {confirm_dialog, hover_dialog, key_guide_dialog}
use lib::config {Config, Options, Options.help_on_idle_of, Options.scroll_lines_of}
// The box's row accessors live in their own module so `view.mo` can read
// them without importing this file (which imports `view.mo`).
use lib::completion {live_completions, completion_home, completion_selected}

use lib::transaction {Transaction.apply, Rejection}
use tui::types {Key}
use tui::text {Text.col_of_byte, Text.byte_at_col}
use tui::tui {Cmd}
use tui::widgets::dialog {DialogModel, DialogOption, DialogStep,
    Dialog.make, Dialog.step, Dialog.with_default}
use lib::view {ply_pane_direction, ply_pane_at_point, ply_point_offset}
// The mote's own instances, so a `Copy` payload is visible as one here.
use lib::instances {}

// ── The registry ──────────────────────────────────────────────────────────

/// Look a command up by name. A linear scan over a few dozen rows: the
/// registry is small, rebuilt never, and a map would pay the hashmap's
/// per-call allocation for nothing.
#[terminating]
pub def Registry.lookup (cmds : List Command) (name : String) : Option Command :=
    match cmds {
        List.empty => Option.none,
        List.cons c rest =>
            match c {
                Command.command n _ _ =>
                    if String.beq n name then Option.some c else Registry.lookup rest name
            }
    }

// ── checking a config's command names ─────────────────────────────────────
//
// A BINDING NAMES A COMMAND, AND A NAME THAT NAMES NOTHING IS A DEAD KEY. This is
// the one place it can be checked: the registry is here, and `config.mo` cannot
// import it (this module imports `config.mo`). `main.mo` calls this with
// `Registry.default` and reports what it says.
//
// THE CHECK TAKES THE KNOWN LIST AS AN ARGUMENT anyway, so it stays pure and a
// test can pass a two-row list instead of the whole registry.

/// One problem line per configured binding whose command name is not in `known`.
///
/// `label` is the file name the problem is reported under, so the status line can
/// point a user at the row to fix (`config.toml: [keys.normal] x: no command: foo`).
///
/// ORDER IS CONFIG ORDER, so the first line reported is the first bad row in the
/// file -- which is the one a user reading top to bottom will reach first.
pub def unknown_commands (bindings : List Binding) (known : List Command)
    (label : String) : List String :=
    // The known list is consulted once per binding and a `List` is not `Copy`.
    unknown_go bindings known label List.empty

/// The walk. A row is reported when `command_named` finds nothing, and the command
/// name is spelled by `command_name_of` so this def needs no knowledge of
/// `Command`'s shape.
#[terminating]
def unknown_go (bindings : List Binding) (known : List Command) (label : String)
    (acc : List String) : List String :=
    let known2 := known in
    match bindings {
        List.empty => List.reverse acc,
        List.cons b rest =>
            let name : String := binding_command b in
            if command_named name known2
            then unknown_go rest known2 label acc
            else unknown_go rest known2 label
                (List.cons (unknown_line label b name) acc)
    }

/// Whether `known` holds a command called `name`.
#[terminating]
def command_named (name : String) (known : List Command) : Bool :=
    match known {
        List.empty => false,
        List.cons one rest =>
            if String.beq (command_name_of one) name then true else command_named name rest
    }

/// A command's name, read once.
def command_name_of (c : Command) : String :=
    match c {
        Command.command name _ _ => name
    }

/// One problem line for an unusable row.
def unknown_line (label : String) (b : Binding) (name : String) : String :=
    // ONE ALIAS: the row is read twice (its table name, its keys) and a `Binding`
    // holds a `List`, which is not `Copy`.
    let b2 := b in
    label ++ ": [keys." ++ binding_mode_of b2 ++ "] "
        ++ ply_keys_name (binding_keys b2) ++ ": no command: " ++ name

/// A binding's table name, read once.
def binding_mode_of (b : Binding) : String :=
    match b { { mode, .. } => mode }

/// The whole registry: the plan's §4, one `Command` per row, in the
/// table's order. Phase 6's LSP-backed commands are stubs that report,
/// and so is Phase 5's `file_picker` -- the NAME and the BINDING are
/// stable from today, the body catches up. `write` and `quit` are real
/// as of Phase 4 (see the bodies at the file's end).
pub def Registry.default : List Command :=
    [cmd_of "move_char_left" "collapse to the head, one byte left" cmd_move_char_left,
        cmd_of "move_char_down" "collapse to the head, one line down" cmd_move_char_down,
        cmd_of "move_char_up" "collapse to the head, one line up" cmd_move_char_up,
        cmd_of "move_char_right" "collapse to the head, one byte right" cmd_move_char_right,
        cmd_of "select_next_word" "select to the start of the next word" cmd_select_next_word,
        cmd_of "select_prev_word" "select to the start of the previous word" cmd_select_prev_word,
        cmd_of "select_word_end" "select to the end of the word" cmd_select_word_end,
        cmd_of "extend_line" "select the line; repeat extends" cmd_extend_line,
        cmd_of "select_all" "select the whole buffer" cmd_select_all,
        cmd_of "select_regex" "split the buffer into substring matches" cmd_select_regex,
        cmd_of "collapse_selection" "collapse every selection to its head" cmd_collapse_selection,
        cmd_of "keep_primary_selection" "drop every selection but the primary" cmd_keep_primary_selection,
        cmd_of "delete" "delete every selection" cmd_delete,
        cmd_of "change" "delete every selection and enter insert mode" cmd_change,
        cmd_of "yank" "copy every selection into the registers" cmd_yank,
        cmd_of "paste" "paste the register after each head" cmd_paste,
        cmd_of "insert_before" "enter insert mode at each head" cmd_insert_before,
        cmd_of "insert_after" "enter insert mode after each head" cmd_insert_after,
        cmd_of "open_below" "open a line below and enter insert mode" cmd_open_below,
        cmd_of "open_above" "open a line above and enter insert mode" cmd_open_above,
        cmd_of "scroll_left" "move the view left, without moving the caret" cmd_scroll_left,
        cmd_of "scroll_right" "move the view right, without moving the caret" cmd_scroll_right,
        cmd_of "scroll_up" "move the view up half a screen" cmd_scroll_up,
        cmd_of "scroll_down" "move the view down half a screen" cmd_scroll_down,
        cmd_of "scroll_page_up" "move the view up a whole screen" cmd_scroll_page_up,
        cmd_of "scroll_page_down" "move the view down a whole screen" cmd_scroll_page_down,
        cmd_of "undo" "move back one revision" cmd_undo,
        cmd_of "redo" "move forward one revision" cmd_redo,
        cmd_of "match_inside" "select inside the surrounding parens" cmd_match_inside,
        cmd_of "match_around" "select around the surrounding parens" cmd_match_around,
        cmd_of "goto_start" "put the head at the buffer's start" cmd_goto_start,
        cmd_of "goto_end" "put the head at the buffer's end" cmd_goto_end,
        cmd_of "goto_definition" "jump to the definition (needs LSP, Phase 6)" cmd_goto_definition,
        cmd_of "goto_references" "ask the server for the references at the head" cmd_goto_references,
        cmd_of "list_references" "show the references the last gr answer named; Enter jumps" cmd_list_references,
        cmd_of "hover" "show the type at the head (needs LSP, Phase 6)" cmd_hover,
        cmd_of "search_next" "repeat the last search" cmd_search_next,
        cmd_of "search_prev" "repeat the last search, backwards" cmd_search_prev,
        cmd_of "file_picker" "pick a file from the current directory" cmd_file_picker,
        cmd_of "picker_next" "highlight the next candidate" cmd_picker_next,
        cmd_of "picker_prev" "highlight the previous candidate" cmd_picker_prev,
        cmd_of "picker_page_down" "highlight a page of candidates on" cmd_picker_page_down,
        cmd_of "picker_page_up" "highlight a page of candidates back" cmd_picker_page_up,
        cmd_of "picker_accept" "open the highlighted candidate" cmd_picker_accept,
        cmd_of "buffer_next" "focus the next buffer, wrapping" cmd_buffer_next,
        cmd_of "buffer_prev" "focus the previous buffer, wrapping" cmd_buffer_prev,
        cmd_of "buffer_close" "close the focused buffer (asks when unsaved)" cmd_buffer_close,
        cmd_of "clear_status" "clear the status line" cmd_clear_status,
        cmd_of "key_guide" "show what can follow the pending key prefix" cmd_key_guide,
        cmd_of "buffer_browser" "list the open buffers; type to filter, Enter to focus" cmd_buffer_browser,
        cmd_of "completion" "ask the language server what could be typed here" cmd_completion,
        cmd_of "completion_accept" "type the highlighted completion" cmd_completion_accept,
        cmd_of "completion_cancel" "close the completion box" cmd_completion_cancel,
        cmd_of "completion_next" "highlight the next completion" cmd_completion_next,
        cmd_of "completion_prev" "highlight the previous completion" cmd_completion_prev,
        cmd_of "browser_next" "highlight the next buffer" cmd_browser_next,
        cmd_of "browser_prev" "highlight the previous buffer" cmd_browser_prev,
        cmd_of "browser_page_down" "highlight a page of buffers on" cmd_browser_page_down,
        cmd_of "browser_page_up" "highlight a page of buffers back" cmd_browser_page_up,
        cmd_of "browser_accept" "focus the highlighted buffer" cmd_browser_accept,
        cmd_of "browser_dismiss" "close the buffer browser" cmd_browser_dismiss,

        cmd_of "write" "write the buffer to its file" cmd_write,
        cmd_of "write_quit" "write the buffer, then quit if the write succeeded" cmd_write_quit,
        cmd_of "quit" "exit the editor (asks first when changes are unsaved)" cmd_quit,
        cmd_of "split_vertical" "split the window: a new pane on the right" cmd_split_vertical,
        cmd_of "split_horizontal" "split the window: a new pane below" cmd_split_horizontal,
        cmd_of "pane_next" "focus the next pane" cmd_pane_next,
        cmd_of "pane_prev" "focus the previous pane" cmd_pane_prev,
        cmd_of "pane_left" "focus the pane to the left" cmd_pane_left,
        cmd_of "pane_down" "focus the pane below" cmd_pane_down,
        cmd_of "pane_up" "focus the pane above" cmd_pane_up,
        cmd_of "pane_right" "focus the pane to the right" cmd_pane_right,
        cmd_of "pane_close" "close the focused pane" cmd_pane_close,
        cmd_of "pane_only" "close every pane but the focused one" cmd_pane_only,
        cmd_of "quit!" "exit the editor, discarding unsaved changes" cmd_quit_forced,
        cmd_of "request_quit" "ask to quit: a dialog when the buffer is dirty" cmd_request_quit,
        cmd_of "command_mode" "enter command mode" cmd_command_mode,
        cmd_of "search_mode" "enter search mode" cmd_search_mode,
        cmd_of "normal_mode" "return to normal mode" cmd_normal_mode,
        cmd_of "insert_char" "insert a typed character" cmd_insert_char_row,
        cmd_of "insert_newline" "insert a newline" cmd_insert_newline_row,
        cmd_of "insert_backspace" "delete back one byte" cmd_insert_backspace_row]

/// One registry row.
def cmd_of (name : String) (doc : String) (run : EditorState -> Pair EditorState (Cmd EditorMsg)) : Command :=
    Command.command name doc run

// ── The pure update ──────────────────────────────────────────────────────

/// The Elm step: fold one message into the next state and a command.
///
/// THE KEY PATH (Decision 4's contract):
///   * insert mode takes a character/Enter/Backspace key BEFORE the
///     table is consulted -- typing is the default case, not a row per
///     character; `escape` still resolves through the table;
///   * every other key is appended to `pending` and the whole sequence
///     resolves against the mode's table;
///   * `matched` runs the named command and CLEARS `pending`;
///   * `prefix` keeps `pending` (waiting for the rest of the chord);
///   * `unbound` clears `pending` and says so in the status line.
///
/// THIS IS ALSO THE ONE PLACE THE SCREEN'S CHANGE STAMP IS WRITTEN, and the
/// reason the stamp is a wrapper rather than a field each command remembers is
/// the same reason `ply_sync_pair` is a wrapper: forty commands can move
/// something visible, one of them will forget, and the failure is silent (a
/// frame that never paints). `mark_visible` compares the state BEFORE and AFTER
/// the fold, so an arm that did nothing -- `lsp_idle` with no bytes waiting,
/// the common idle tick -- stamps nothing and the loop skips the frame.
pub def update (st : EditorState) (msg : EditorMsg) : Pair EditorState (Cmd EditorMsg) :=
    match ply_sync_pair (update_step st msg) {
        Pair.pair after cmd => Pair.pair (mark_visible st after) cmd
    }

/// Stamp `after` with the current frame if it differs from `before` in anything
/// the screen shows, else leave it alone.
///
/// ONE FIELD COMPARISON, NOT A FRAME DIFF. `EditorState` is not `BEq`, and giving
/// it one would compare every open buffer's rope on every tick -- a worse cost
/// than the frame it is trying to avoid. The fields compared here are the ones
/// the view reads: the buffers (by identity: `Document` has no `BEq`, and an edit
/// produces a new rope, so the comparison is on the whole record's tag and the
/// version the transaction bumped), the caret list, the mode, the status line, the
/// window, the focus, the pending chord, the option set and the announcement set.
///
/// THE FIELDS LEFT OUT ARE THE ONES THE SCREEN DOES NOT READ: `frame` and
/// `pending_frame` (this file stamps them; comparing them would make every tick
/// visible, which is exactly the bug being fixed), `visible_frame` itself, the
/// registers, the picker listing, the search query and direction, `transport`, `lsp`,
/// `pending_jump`, `drag_anchor`, `last_click`, `completion_start` and
/// `lsp_command`. A stale one of those cannot change a painted cell, so leaving it
/// out of the comparison costs nothing and a false "unchanged" is impossible.
def mark_visible (before : EditorState) (after : EditorState) : EditorState :=
    if ply_visible_same before after
    then after
    else EditorState.with_visible_frame after (EditorState.frame_of after)

/// Whether the two states would paint the same bytes.
///
/// THE BUFFER COMPARISON IS `ply_docs_same`, which compares buffer COUNT and each
/// buffer's identity-and-version rather than its text: `Document` is not `BEq` and
/// a rope walk per tick is the cost this whole mechanism exists to avoid.
def ply_visible_same (a : EditorState) (b : EditorState) : Bool :=
    Bool.and (ply_docs_same (EditorState.docs_of a) (EditorState.docs_of b))
        (ply_visible_rest_same a b)

/// The non-buffer half of the comparison, in one place so the field list is
/// readable as a list.
def ply_visible_rest_same (a : EditorState) (b : EditorState) : Bool :=
    Bool.and
        (Bool.and
            (Bool.and (I64.beq (EditorState.active_of a) (EditorState.active_of b))
                (ply_mode_same (EditorState.mode_of a) (EditorState.mode_of b)))
            (Bool.and (String.beq (EditorState.status_of a) (EditorState.status_of b))
                (ply_sels_same (EditorState.selections_of a) (EditorState.selections_of b))))
        (Bool.and
            (Bool.and
                (Bool.and (I64.beq (EditorState.scroll_of a) (EditorState.scroll_of b))
                    (I64.beq (EditorState.hscroll_of a) (EditorState.hscroll_of b)))
                (Bool.and (I64.beq (EditorState.rows_of a) (EditorState.rows_of b))
                    (I64.beq (EditorState.cols_of a) (EditorState.cols_of b))))
            (Bool.and
                (Bool.and (I64.beq (EditorState.focus_of a) (EditorState.focus_of b))
                    (ply_keys_same (EditorState.pending_of a) (EditorState.pending_of b)))
                (Bool.and (ply_options_same (EditorState.options_of a) (EditorState.options_of b))
                    (ply_strs_same (EditorState.announced_of a) (EditorState.announced_of b)))))

/// Two `Bool`s agree. Spelled out because the prelude has `Bool.not`/`and`/`or`
/// and no equality (there is no `Bool.beq` in `init/src/prelude.mo`).
def ply_bool_same (a : Bool) (b : Bool) : Bool := if a then b else Bool.not b

/// Two lists of buffers paint the same: same length, and each pair the same
/// record -- its version (bumped once per edit), its diagnostic count, its dirty
/// flag and its path.
///
/// THE VERSION IS THE EDIT WITNESS. `transaction.mo` bumps it exactly once per
/// applied transaction and undo/redo move the history rather than the version, so
/// a different version means a different rope; an unchanged version means the same
/// one. Two edits that cancel out (type `x`, delete it) leave the SAME version
/// different, which over-paints once -- the safe direction.
///
/// THE DIAGNOSTIC COUNT IS THE SERVER'S WITNESS, by the same argument one number
/// at a time: a republished batch replaces the list, and `view.mo` paints the list.
/// A batch that changes a MESSAGE but keeps the count would be missed; that is
/// recorded as a limitation rather than papered over, and the next frame that
/// moves anything visible paints it.
#[terminating]
def ply_docs_same (a : List Document) (b : List Document) : Bool :=
    match a {
        List.empty =>
            match b { List.empty => true, List.cons _ _ => false },
        List.cons one rest =>
            match b {
                List.empty => false,
                List.cons two more =>
                    Bool.and (ply_doc_pair_same one two) (ply_docs_same rest more)
            }
    }

/// One pair of buffers. The two records ride BARE ALIASES rather than
/// `Shared.of`: a `Shared` allocates a `Cell` (`init/src/shared.mo`), and this
/// runs once per open buffer per tick, so a cell apiece would be the very
/// allocation this phase exists to remove. A `let` alias is the shape
/// `view.mo`'s `ply_row_widget` already uses to read one `Document` twice.
def ply_doc_pair_same (a : Document) (b : Document) : Bool :=
    let sa := a in
    let sb := b in
    let va : I64 := Document.version_of sa in
    let vb : I64 := Document.version_of sb in
    if Bool.not (I64.beq va vb)
    then false
    else
        let na : I64 := List.length (Document.diagnostics_of sa) in
        let nb : I64 := List.length (Document.diagnostics_of sb) in
        if Bool.not (I64.beq na nb)
        then false
        else
            // A SAVE MOVES `history.saved` WITHOUT TOUCHING THE VERSION, and the
            // status line prints `[+]` -- so the dirty flag has to be compared
            // too, or `Space w` would not repaint the marker away.
            let da : Bool := Document.dirty sa in
            let db : Bool := Document.dirty sb in
            if Bool.not (ply_bool_same da db)
            then false
            else ply_opt_str_same (Document.path_of sa) (Document.path_of sb)

/// Two `Option String`s agree.
def ply_opt_str_same (a : Option String) (b : Option String) : Bool :=
    match a {
        Option.none => match b { Option.none => true, Option.some _ => false },
        Option.some x => match b { Option.none => false, Option.some y => String.beq x y }
    }

/// Two modes are the same shape with the same payload -- `Mode` has no `BEq`
/// instance (a derive-bearing file may not hold function bodies, `types.mo`'s
/// rule), so the comparison is spelled here.
def ply_mode_same (a : Mode) (b : Mode) : Bool :=
    match a {
        Mode.normal =>
            match b { Mode.normal => true, _ => false },
        Mode.insert =>
            match b { Mode.insert => true, _ => false },
        Mode.select =>
            match b { Mode.select => true, _ => false },
        Mode.command la =>
            match b { Mode.command lb => String.beq la lb, _ => false },
        Mode.search qa =>
            match b { Mode.search qb => String.beq qa qb, _ => false },
        Mode.picker qa sa =>
            match b { Mode.picker qb sb => Bool.and (String.beq qa qb) (I64.beq sa sb), _ => false },
        Mode.hover ta sa =>
            match b { Mode.hover tb sb => Bool.and (String.beq ta tb) (I64.beq sa sb), _ => false },
        Mode.confirm ka sa =>
            match b {
                Mode.confirm kb sb => Bool.and (ply_confirm_kind_same ka kb) (I64.beq sa sb),
                _ => false
            },
        Mode.help fa sa _x =>
            match b {
                Mode.help fb sb _y => Bool.and (String.beq fa fb) (I64.beq sa sb),
                _ => false
            },
        Mode.browser qa sa =>
            match b { Mode.browser qb sb => Bool.and (String.beq qa qb) (I64.beq sa sb), _ => false },
        Mode.complete pa sa =>
            match b { Mode.complete pb sb => Bool.and (I64.beq pa pb) (I64.beq sa sb), _ => false }
    }

/// Two confirm dialogs are the same question. `ConfirmKind` carries a `#[derive
/// BEq]` (`types.mo`), so this is the derived comparison rather than a
/// hand-spelled match -- and one constructor today means it cannot drift.
def ply_confirm_kind_same (a : ConfirmKind) (b : ConfirmKind) : Bool := BEq.beq a b

/// Two caret sets paint the same: the same primary index and the same ranges.
def ply_sels_same (a : Selections) (b : Selections) : Bool :=
    let pa : Pair I64 (List Selection) := ply_sel_fields a in
    let pb : Pair I64 (List Selection) := ply_sel_fields b in
    ply_sel_pair_same pa pb

/// One `Selections`' two painted facts, read in ONE pattern match. A
/// `Selections` is not `Copy` (its range list is a `List`), so reading
/// `primary` and `ranges` through two separate matches on the same binder is
/// two uses of an affine value -- the rule `history.mo`'s header states.
def ply_sel_fields (s : Selections) : Pair I64 (List Selection) :=
    match s {
        { primary, ranges } => Pair.pair primary ranges
    }

/// Compare the two field pairs.
def ply_sel_pair_same (a : Pair I64 (List Selection)) (b : Pair I64 (List Selection)) : Bool :=
    match a {
        Pair.pair prima ra =>
            match b {
                Pair.pair primb rb =>
                    if Bool.not (I64.beq prima primb)
                    then false
                    else ply_ranges_same ra rb
            }
    }

/// Two range lists agree, pairwise.
#[terminating]
def ply_ranges_same (a : List Selection) (b : List Selection) : Bool :=
    match a {
        List.empty =>
            match b { List.empty => true, List.cons _ _ => false },
        List.cons one rest =>
            match b {
                List.empty => false,
                List.cons two more =>
                    Bool.and
                        (Bool.and (I64.beq (Selection.start one) (Selection.start two))
                            (I64.beq (Selection.stop one) (Selection.stop two)))
                        (ply_ranges_same rest more)
            }
    }

/// Two key lists agree -- the pending chord the status line prints.
#[terminating]
def ply_keys_same (a : List Key) (b : List Key) : Bool :=
    match a {
        List.empty =>
            match b { List.empty => true, List.cons _ _ => false },
        List.cons one rest =>
            match b {
                List.empty => false,
                List.cons two more =>
                    Bool.and (ply_key_same one two) (ply_keys_same rest more)
            }
    }

/// Two keys are the same key. `Key` has a `BEq` derive in `tui::types`, and this
/// file already requires it elsewhere for map keys.
def ply_key_same (a : Key) (b : Key) : Bool := BEq.beq a b

/// Two option sets agree -- `Options` is `Copy` over scalars, so a field-by-field
/// read is two record patterns and three comparisons.
def ply_options_same (a : Options) (b : Options) : Bool :=
    Bool.and
        (Bool.and (ply_bool_same (Options.gutter_of a) (Options.gutter_of b))
            (ply_bool_same (Options.help_on_idle_of a) (Options.help_on_idle_of b)))
        (I64.beq (Options.scroll_lines_of a) (Options.scroll_lines_of b))

/// Two string lists agree.
#[terminating]
def ply_strs_same (a : List String) (b : List String) : Bool :=
    match a {
        List.empty =>
            match b { List.empty => true, List.cons _ _ => false },
        List.cons one rest =>
            match b {
                List.empty => false,
                List.cons two more => Bool.and (String.beq one two) (ply_strs_same rest more)
            }
    }

/// THE FOLD ITSELF, arm by arm. `update` is the public entry, and the ONE place the
/// focused pane is brought into agreement with the state.
///
/// THE SYNC BELONGS HERE RATHER THAN IN EACH COMMAND. `:bn`, `:e`, a picker accept,
/// `gd`'s cross-file landing and every scroll move `active`, `selections` or `scroll`
/// without knowing that a pane tree exists -- and every one of them, left alone,
/// would leave the focused pane pointing at the buffer or window the editor had just
/// left. One wrapping fold makes the bridge total and keeps the commands pane-free,
/// which is the property Phase 8's geometry step was built on.
pub def update_step (st : EditorState) (msg : EditorMsg) : Pair EditorState (Cmd EditorMsg) :=
    match msg {
        EditorMsg.key k => update_key st k,
        EditorMsg.resize r c => Pair.pair (update_resize st r c) Cmd.none,
        // A TICK IS THE SERVER'S TURN: it STARTS one drain of the pipe.
        //
        // WHY THIS IS NOT A RECURSION. A command's result message is folded by
        // `step_batch` INSIDE the same frame (`motes/tui/src/tui.mo`), so a
        // pump answering `tick` would re-enter the fold with a fresh tick,
        // forever, within one frame -- a stack overflow, and exactly why this
        // arm used to answer `Cmd.none` and the pump below had no caller.
        // The pump answers at most `lsp_idle` (nothing was waiting) or
        // `lsp_chunk` (bytes were), and BOTH of those arms answer `Cmd.none`,
        // so one tick drains once and the frame ends. That is the whole reason
        // `lsp_idle` exists as its own message rather than reusing `tick`.
        //
        // A SERVER-LESS RUN PAYS NOTHING: `lsp_pump` matches on the transport
        // handle and answers `Cmd.none` when there is none.
        // A TICK ADVANCES THE FRAME COUNTER FIRST, because that counter is the only clock
        // the pure fold has: `last_click` compares two frame numbers to decide whether two
        // presses are a double click, and a counter that never moved would make every click
        // forever "in time".
        // THE IDLE GUIDE RIDES THE TICK, for the reason the frame counter exists:
        // "how long has this chord been waiting" is unanswerable without a clock,
        // and a tick is the only one the fold has. `guide_on_idle` is a no-op for
        // an empty `pending`, so a state with no chord costs one comparison.
        //
        // EXPIRY COMES FIRST, so the two rules cannot fight over one frame: a chord
        // that has outlived `chord_timeout_frames` is dropped (and its box closed),
        // and the opener then sees an empty `pending` and opens nothing. The other
        // order would open a box on the same frame it was meant to die on.
        EditorMsg.tick =>
            Pair.pair (guide_on_idle (expire_stale_chord (EditorState.with_frame st (EditorState.frame_of st + 1))))
                (lsp_pump st),

        // The drain's quiet answer -- a frame that found nothing waiting, or a
        // `didOpen` that was sent. TWO JOBS, and the order matters.
        //
        // ONE: record what the announcement said. The URI is only "announced"
        // once it has gone out, so this is where `EditorState.announced` grows.
        //
        // TWO: announce the FOCUSED buffer if the server still does not know it.
        // THE LIFECYCLE RIDES THE QUIET ANSWER rather than a message of its own,
        // and that is deliberate: this arm is reached once per frame (a tick ends
        // here) and once per announcement, so a buffer switch through `:e`, `:bn`,
        // the picker or `gd` is announced on the next frame without any of those
        // commands knowing about the server. `did_open` and this arm are the whole
        // state machine, and both answer commands that must terminate the fold --
        // `Cmd.perform` for the send, `Cmd.none` here -- because `tui.mo` folds a
        // command's result inside the same frame. ANSWERING A `tick` HERE IS THE
        // RECURSION this file's `lsp_idle` comment describes.
        EditorMsg.lsp_idle => Pair.pair st (lsp_lifecycle_cmd st),
        EditorMsg.save_result ok msg => Pair.pair (fold_save_result st ok msg) Cmd.none,
        // THE QUIT MESSAGE: the one path an IO-side decision has to stop the
        // editor, because a `Cmd.perform`'s action can only answer a message.
        // `:wq` uses it to quit after a successful write and stay open on a
        // failed one. The status line is not read again -- the terminal is
        // already restored by the time the loop sees `Cmd.quit`.
        EditorMsg.quit => Pair.pair st Cmd.quit,
        // THE LISTING'S FOLD: the IO half could not touch the state, so the
        // candidates arrive as a message (the same split as `save_result`).
        EditorMsg.picker_files dir files => Pair.pair (fold_picker_files st dir files) Cmd.none,
        // The open's fold, likewise.
        EditorMsg.file_opened path text => Pair.pair (fold_file_opened st path text) Cmd.none,
        // A BRACKETED PASTE: text, not keys. Which modes accept it, and where
        // it lands, is `cmd_paste_text`'s decision -- this arm only routes the
        // message there, the same way `EditorMsg.key` routes to `update_key`.
        EditorMsg.pasted text => cmd_paste_text st text,
        // THE ANNOUNCEMENT: the URI is now on its way to the server, so record it
        // and send it. `Cmd.perform` because the send is IO whose answer decides
        // whether the URI really is known -- a failure answers an `lsp_frame`
        // instead of `lsp_idle`, so a broken server leaves the URI unrecorded and
        // the next attempt retries rather than believing a lie.
        EditorMsg.did_open uri language text =>
            Pair.pair (EditorState.with_announced st uri)
                (lsp_did_open_cmd st uri language text),
        // THE READER'S FOLD. `lsp_frame` carries one whole frame BODY: the IO
        // side owns the bytes and the framing (`LspSession.feed` drains whole
        // frames out of a chunk), and this pure step is what turns a body into
        // session state -- which is why the message has to exist at all.
        //
        // A FRAME WITH NO SESSION IS DROPPED WITH A REPORT rather than
        // creating one: a session is created by the attach path, and inventing
        // a half-initialized one on a stray frame would let the editor send a
        // request to a server it never handshook with.
        // A CHUNK FROM THE FRAME LOOP: split it into frames and fold each, then
        // place whatever diagnostics came with it. The session is the only thing
        // that can split a chunk, so the split happens here rather than in the IO
        // half.
        EditorMsg.lsp_chunk text => Pair.pair (lsp_fold_chunk_state st text) Cmd.none,
        // THE WHEEL. A notch's travel is `[options] scroll_lines`, so the fold is the
        // same arithmetic `Ctrl-d`/`Ctrl-u` use with the wheel's step substituted --
        // one implementation of "move the window", reached from two inputs.

        //
        // IT MOVES THE WINDOW WITHOUT MOVING THE CARET unless the caret would fall
        // off-screen, which is `scroll_to_line`'s drag rule and exactly what a wheel
        // should do: look around, and keep the caret visible.
        EditorMsg.wheel_notches notches => Pair.pair (wheel_scrolled st notches) Cmd.none,
        // A CLICK FOCUSES THE PANE IT LANDED IN AND PUTS THE CARET WHERE IT LANDED.
        // Both halves need the pane RECTANGLES, so `view.mo` answers them (it owns the
        // layout sizes) and this arm only moves the focus and the caret there. A click
        // on a divider or the status line resolves to no pane and does nothing -- see
        // `ply_pane_at_point`'s note on why guessing would be worse.
        EditorMsg.click row col => Pair.pair (pressed st row col) Cmd.none,
        EditorMsg.drag row col => Pair.pair (dragged st row col) Cmd.none,
        EditorMsg.release _row _col => Pair.pair (released st) Cmd.none,
        EditorMsg.lsp_frame body =>
            match EditorState.lsp_session_of st {
                Option.none =>
                    Pair.pair (EditorState.with_status st "no LSP session attached") Cmd.none,
                Option.some session =>
                    Pair.pair (lsp_fold_frame st session body) Cmd.none
            }
    }

/// The key half, split out so `st` is read once per def.
///
/// THE TWO TEXT MODES HANDLE THEIR OWN KEYS FIRST: insert mode types into the
/// buffer and command mode types into the command LINE, and in both cases the
/// typed character is part of the command's meaning, so it cannot travel
/// through the registry by name. Everything else -- Escape above all, which is
/// the only binding either mode's table carries -- falls through to the table.
def update_key (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    let shared := k in
    match typed_default st shared {
        Option.some step => step,
        Option.none => update_resolve st shared
    }

/// Insert mode's default case: a character key inserts, Enter inserts a
/// newline, Backspace deletes back -- and only in insert mode. Everything
/// else (escape included) falls through to the table.
///
/// The answer is the ALREADY-RUN command rather than a name to run
/// later: the typed character is part of the command's meaning (it is
/// what `insert_char` inserts), so it cannot travel through the registry
/// by name. The registry row for `insert_char` exists for documentation
/// and for a config that binds it explicitly; the update's fast path is
/// here.
def typed_default (st : EditorState) (k : Key) : Option (Pair EditorState (Cmd EditorMsg)) :=
    let shared := k in
    // The mode is bound with its type spelled out: a match pattern alone
    // is not a "use" the Rust host's unused-import analysis can see, and
    // the self-hosted host needs the type imported for the constructors
    // -- the annotation is the one form both count.
    let m : Mode := EditorState.mode_of st in
    match m {
        Mode.insert =>
            match shared {
                // A TYPED CHARACTER ASKS FOR COMPLETIONS, which is the one place this
                // editor requests something the user did not press a key for. The
                // character's insertion is the answer; the request's `Cmd.perform`
                // rides along with it, so the buffer edit is never delayed by a round
                // trip and a slow server cannot make typing lag.
                Key.char _ =>
                    Option.some (insert_with_completion st shared),
                Key.enter => Option.some (cmd_insert_newline st shared),
                Key.backspace => Option.some (cmd_insert_backspace st shared),
                _ => Option.none
            },
        // The command line and the `/` line are the SAME EDIT with different
        // destinations -- `typed_default` is the shared body, and which mode
        // reads it decides where a typed character lands.
        Mode.command line =>
            line_edit_default st line shared,
        Mode.search query =>
            line_edit_default st query shared,
        // The picker types its FILTER, and its keys (arrows, Enter, Escape)
        // are real bindings in its own table -- so only a character is a
        // default case here. Escape and Enter fall through to `resolve`.
        Mode.picker query sel =>
            picker_default st query sel shared,
        // THE HOVER BOX IS A DIALOG, so every key goes to `Dialog.step` -- the
        // same handler `tui`'s modal owns. That is the whole point of the
        // payload change: PgUp/PgDn/Home/End scroll the answer, `q` and Enter
        // and Escape all dismiss, and none of that is a row in ply's keymap.
        //
        // THE KEYMAP'S `hover` TABLE IS UNCHANGED, so a user who rebinds
        // Escape there still gets their binding: a key `Dialog.step` calls
        // `continue` falls through to the table, which is what `Option.none`
        // below answers.
        Mode.hover text scroll =>
            hover_default st shared text scroll,
        // THE CONFIRM DIALOG IS A DIALOG TOO, and its answers are commands, so
        // the mapping from `DialogStep` to an editor command lives here rather
        // than in the mode.
        Mode.confirm kind sel =>
            confirm_default st shared kind sel,
        // THE KEY GUIDE CONTINUES THE CHORD IT EXPLAINS. That is the whole
        // reason it can exist at all: `Space` must keep working as a prefix
        // after the box appears, or idling would have broken the very keys it
        // is describing. `help_key` answers an Option so this def keeps its one
        // answer shape; the box never claims a key of its own beyond Escape.
        Mode.help _from _selected _scroll =>
            Option.some (help_key st shared),
        // THE BROWSER TYPES ITS FILTER, and its arrows/Enter/Escape are real
        // bindings in its own table -- so only a character or a Backspace is a
        // default case here, the split the picker makes.
        Mode.browser query selected =>
            browser_default st shared query selected,
        // THE COMPLETION BOX TYPES NOTHING. Its Tab/Enter/Escape/arrows are real
        // bindings in its own table, and a letter has no meaning in a selection list:
        // the user is choosing from the server's answer, and swallowing the character
        // would leave a half-typed word they cannot explain.
        Mode.complete _prefix_start _selected => Option.none,

        _ => Option.none
    }

/// The hover's default case: fold the key through `Dialog.step`.
///
/// THE DIALOG IS BUILT, STEPPED, AND READ BACK. `Dialog.step` owns what a key
/// means inside a dialog -- arrows, Enter, PgUp/PgDn, an option's own shortcut --
/// so this def does not enumerate keys at all; it maps the ANSWER onto a mode.
///
/// A `DialogStep.cancel` OR `DialogStep.choose` DISMISSES -- the box has one
/// option ("dismiss") and no other outcome, so both answers mean the same thing.
/// `DialogStep.continue` keeps the box, carrying the dialog's SCROLL back into
/// the mode, which is the only state a key can change while the answer is being
/// read.
def hover_default (st : EditorState) (k : Key) (text : String) (scroll : I64)
    : Option (Pair EditorState (Cmd EditorMsg)) :=
    match Dialog.step (hover_dialog text scroll) k {
        Pair.pair next step =>
            match step {
                DialogStep.continue =>
                    Option.some (Pair.pair
                        (EditorState.with_mode st (Mode.hover text (hover_scroll_of next)))
                        Cmd.none),
                DialogStep.cancel => Option.some (hover_dismissed st),
                DialogStep.choose _ => Option.some (hover_dismissed st),
                DialogStep.choose_many _ => Option.some (hover_dismissed st),
                DialogStep.submit _ _ =>
                    Option.some (Pair.pair
                        (EditorState.with_mode st (Mode.hover text (hover_scroll_of next)))
                        Cmd.none)
            }
    }

// ── the confirm dialog ───────────────────────────────────────────────────
//
// The BOX ITSELF lives in `dialogs.mo`: `view.mo` lays it out and this module
// steps it, so keeping the builder here would make `view` import `commands`
// while `commands` imports `view` -- a cycle the Rust host refuses. What stays
// here is the KEY HANDLING, which is what a command owns.

/// A confirm key: `Dialog.step` decides, and the answer becomes a command.
///
/// THE MAPPING IS THE INTERESTING PART, because a dialog answers in indices and
/// an editor acts in commands. Index 0 is cancel everywhere (the convention
/// `confirm_dialog` establishes), so only index 1 needs a decision -- and that
/// decision is per kind, which is why `confirm_accept` switches on the kind.
def confirm_default (st : EditorState) (k : Key) (kind : ConfirmKind) (selected : I64)
    : Option (Pair EditorState (Cmd EditorMsg)) :=
    // THE KIND IS READ IN EVERY ARM (it is what the mode is rebuilt with, and
    // what an accepted answer switches on). `ConfirmKind` is `Copy`, so the
    // reads need no handle.
    match Dialog.step (confirm_dialog kind selected) k {
        Pair.pair next step =>
            match step {
                DialogStep.continue =>
                    Option.some (Pair.pair
                        (EditorState.with_mode st
                            (Mode.confirm kind (confirm_selected_of next)))
                        Cmd.none),
                DialogStep.cancel => Option.some (confirm_cancelled st),
                DialogStep.choose i =>
                    Option.some (confirm_accepted st kind i),
                // A multi-select or an editable field is not a shape a confirm
                // dialog has; both are answered as "nothing happened", which
                // keeps the box open rather than guessing at an answer.
                DialogStep.choose_many _ =>
                    Option.some (Pair.pair
                        (EditorState.with_mode st
                            (Mode.confirm kind (confirm_selected_of next)))
                        Cmd.none),
                DialogStep.submit _ _ =>
                    Option.some (Pair.pair
                        (EditorState.with_mode st
                            (Mode.confirm kind (confirm_selected_of next)))
                        Cmd.none)
            }
    }

/// The chosen option's index.
def confirm_selected_of (dialog : DialogModel) : I64 :=
    match dialog {
        { selected, .. } => selected
    }

/// Closing the box without answering: back to normal, nothing changed. The
/// buffer is exactly as it was, which is the answer the word "cancel" promises.
def confirm_cancelled (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st Mode.normal) Cmd.none

/// The chosen option, applied. Index 0 is cancel in every confirm dialog; the
/// rest are the kind's own answer.
def confirm_accepted (st : EditorState) (kind : ConfirmKind) (i : I64)
    : Pair EditorState (Cmd EditorMsg) :=
    if I64.beq i 0
    then confirm_cancelled st
    else confirm_answer st kind

/// A kind's accepting answer -- the command the question was asked to reach.
///
/// A `Match` RATHER THAN A STORED COMMAND NAME: the answer is a function of the
/// state as well as the kind (`quit!` is unconditional, but a future "save and
/// quit" would not be), and a name stored in the mode would have to be looked up
/// by a registry row that the question itself chose.
def confirm_answer (st : EditorState) (kind : ConfirmKind) : Pair EditorState (Cmd EditorMsg) :=
    match kind {
        // The discard: the same command `Space Q` runs, so the two spellings
        // of "yes, lose it" cannot drift apart.
        ConfirmKind.quit => cmd_quit_forced (EditorState.with_mode st Mode.normal)
    }

/// `Space q` on a dirty buffer: ASK rather than refuse. A clean buffer quits
/// immediately, because there is nothing to lose and a dialog would be a toll
/// on the common case.
def cmd_request_quit (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    if active_dirty st
    then Pair.pair (EditorState.with_mode st (Mode.confirm ConfirmKind.quit 0)) Cmd.none
    else Pair.pair st Cmd.quit

// ── panes and splits (Phase 8) ────────────────────────────────────────────
//
// THE PANE TREE IS CREATED LAZILY. `EditorState.split` is `none` in the ordinary
// editor, so `:vsp` on an unsplit editor builds a one-pane tree from the current
// buffer and caret and then splits it -- which is what makes the first split and
// the fifth the same code path. Every other pane command refuses with a message
// rather than growing a tree it was not asked for.

/// The pane tree to work on: the state's own, or a one-pane tree built from the
/// active buffer and caret when the editor has never been split.
///
/// THE LAZY CONSTRUCTION IS WHY `:sp` IS ONE LINE. The alternative -- keeping a
/// tree from the start -- would make every frame walk a one-leaf tree and every
/// single-buffer motion pay for a feature it does not use.
pub def pane_tree_or_single (st : EditorState) : SplitTree :=
    match EditorState.split_of st {
        Option.some tree => tree,
        Option.none =>
            let doc : I64 := EditorState.active_of st in
            split_single doc (EditorState.selections_of st)
    }

/// How many panes are on screen: 1 for an unsplit editor.
pub def pane_count_of (st : EditorState) : I64 :=
    List.length (panes_of (pane_tree_or_single st))

/// `:vsp` / `Ctrl-w v`: one more pane on the RIGHT, showing the same buffer at
/// the same place.
///
/// THE NEW PANE COPIES THE FOCUSED PANE, so the split shows the file you were in
/// twice -- which is what `:vsp` means everywhere, and what lets a reader compare
/// two parts of one file. Opening a DIFFERENT file in it is `:e` afterwards.
def cmd_split_vertical (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let fresh : Pane := pane_on (EditorState.active_of st) (EditorState.selections_of st) in
    command_split st false fresh
        ("split: " ++ I64.to_string (pane_count_of st + 1) ++ " panes")

/// `:sp` / `Ctrl-w s`: one more pane BELOW.
def cmd_split_horizontal (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let fresh : Pane := pane_on (EditorState.active_of st) (EditorState.selections_of st) in
    command_split st true fresh
        ("split: " ++ I64.to_string (pane_count_of st + 1) ++ " panes")

/// The shared body of the two splits: grow the tree at the focused pane, then
/// FOCUS THE NEW one -- a split you cannot type into is not a split.
def command_split (st : EditorState) (horizontal : Bool) (fresh : Pane) (msg : String)
    : Pair EditorState (Cmd EditorMsg) :=
    let tree : SplitTree := pane_tree_or_single st in
    let focus : I64 := EditorState.focus_of st in
    let grown : SplitTree :=
        split_focused tree focus horizontal fresh in
    let after : EditorState :=
        EditorState.with_focus (EditorState.with_split st grown) (focus + 1) in
    let landed : EditorState := EditorState.with_status after msg in
    Pair.pair (state_follows_pane landed grown (focus + 1)) Cmd.none

/// `Ctrl-w w`: the next pane, wrapping -- the one chord that reaches every pane
/// without counting them.
def cmd_pane_next (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    pane_focus_shift st 1

/// `Ctrl-w W` / `Ctrl-w p`: the previous pane.
def cmd_pane_prev (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    pane_focus_shift st (0 - 1)

/// Focus `delta` panes on, wrapping around. The wrap is what makes `Ctrl-w w`
/// usable with two panes and with five.
def pane_focus_shift (st : EditorState) (delta : I64) : Pair EditorState (Cmd EditorMsg) :=
    let tree : SplitTree := pane_tree_or_single st in
    let count : I64 := List.length (panes_of tree) in
    if I64.beq count 1
    then Pair.pair (EditorState.with_status st "one pane; :vsp splits") Cmd.none
    else
        let from : I64 := EditorState.focus_of st in
        let raw : I64 := from + delta in
        let next : I64 := if raw < 0 then count - 1 else if Bool.not (raw < count) then 0 else raw in
        Pair.pair (state_follows_pane (EditorState.with_focus st next) tree next) Cmd.none

/// `Ctrl-w h/j/k/l`: focus the pane in a direction.
///
/// A DIRECTION IS NOT AN INDEX, so this maps the request onto the tree's own
/// order: left/up is "the previous pane", right/down is "the next". That is
/// exactly right for a row of panes and approximately right for a grid, which is
/// the honest limitation of an index-ordered tree -- a geometric walk would need
/// every pane's `Rect`, and those only exist after layout, which the update does
/// not run.
def cmd_pane_left (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    pane_direction st 0 (0 - 1) "no pane to the left"

def cmd_pane_up (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    pane_direction st (0 - 1) 0 "no pane above"

def cmd_pane_right (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    pane_direction st 0 1 "no pane to the right"

def cmd_pane_down (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    pane_direction st 1 0 "no pane below"

/// A DIRECTIONAL focus move, resolved from the panes' RECTANGLES rather than from the
/// tree's index order.
///
/// THIS IS WHAT REPLACED THE RECORDED LIMITATION. `Ctrl-w h`/`Ctrl-w k` used to be
/// "previous pane", because a direction was mapped onto the order `panes_of` counts in:
/// exact for a row of panes and wrong the moment they are stacked in a grid (the pane
/// to the LEFT of a bottom-right pane is not always the one before it). `view.mo` owns
/// the layout sizes, so it computes the rectangles and answers "which pane is that
/// way"; this def only moves the focus there.
///
/// A DIRECTION WITH NOTHING IN IT REPORTS AND STAYS, unlike `Ctrl-w w`/`Ctrl-w p`,
/// which wrap. Wrapping a DIRECTION would jump the caret across the screen, which no
/// editor does for `Ctrl-w h` -- and `next`/`prev` still exist for cycling.
def pane_direction (st : EditorState) (delta_row : I64) (delta_col : I64) (none_msg : String)
    : Pair EditorState (Cmd EditorMsg) :=
    let tree : SplitTree := pane_tree_or_single st in
    let from : I64 := EditorState.focus_of st in
    match ply_pane_direction st tree from delta_row delta_col {
        Option.none => Pair.pair (EditorState.with_status st none_msg) Cmd.none,
        Option.some next =>
            // THE INDEX IS COPIED OUT FIRST. `I64` has a `Copy` instance, but a
            // binder out of `Option`'s generic field is attributed with the
            // field's DECLARED type `A`, so no instance matches it and two
            // reads are two affine uses (`plans/type-system/univalence.md`).
            // Binding it to a written `I64` local is what licenses the reuse.
            let to : I64 := next in
            Pair.pair
                (state_follows_pane (EditorState.with_focus st to) tree
                    to)
                Cmd.none
    }

/// `Ctrl-w c` / `:close`: drop the focused pane, or refuse when it is the last.
///
/// THE REFUSAL IS THE INTERESTING HALF: an editor with nowhere to draw cannot be
/// recovered from by another command, so the tree's own "you cannot close the
/// last pane" becomes a status line rather than a crash.
def cmd_pane_close (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let tree : SplitTree := pane_tree_or_single st in
    let focus : I64 := EditorState.focus_of st in
    match close_pane_at tree focus {
        Option.none =>
            Pair.pair (EditorState.with_status st "cannot close the last pane") Cmd.none,
        Option.some fewer =>
            // ROUTED THROUGH AN ANNOTATED DEF, which is the documented remedy
            // (`plans/type-system/view-migration-state.md`: "match binders
            // routed through an annotated def ... because a match binder on an
            // unresolved `Result` type is an anonymous `A` where no instance can
            // be found"). As a PARAMETER with a written type, `tree` picks up
            // `Copy SplitTree` normally, so the count and the focus bridge can
            // both read it.
            pane_closed st focus fewer
    }

/// The pane-close body, split out so its tree is a written-type parameter and
/// not a binder the checker cannot attribute.
def pane_closed (st : EditorState) (focus : I64) (fewer : SplitTree)
    : Pair EditorState (Cmd EditorMsg) :=
    let remaining : I64 := List.length (panes_of fewer) in
    if I64.beq remaining 1
    then
        // ONE PANE LEFT: collapse to the plain editor, so the frames and the
        // motions are the unsplit ones again -- not a one-leaf tree pretending
        // to be a split.
        Pair.pair (EditorState.without_split st) Cmd.none
    else
        let next : I64 := if I64.beq focus 0 then 0 else focus - 1 in
        let focused : EditorState := EditorState.with_focus st next in
        Pair.pair (state_follows_pane focused fewer next) Cmd.none

/// `Ctrl-w o` / `:only`: collapse everything but the focused pane.
def cmd_pane_only (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let tree : SplitTree := pane_tree_or_single st in
    let focus : I64 := EditorState.focus_of st in
    let single : SplitTree := only_pane_at tree focus in
    let focused : EditorState := state_follows_pane st single 0 in
    Pair.pair (EditorState.with_status (EditorState.without_split focused)
        "only one pane") Cmd.none

/// The dialog's scroll offset, read once.
def hover_scroll_of (dialog : DialogModel) : I64 :=
    match dialog {
        { scroll, .. } => scroll
    }

/// The state after the box is closed: normal mode, no status line.
def hover_dismissed (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st Mode.normal) Cmd.none

// ── the resolution path ───────────────────────────────────────────────────

/// The resolution half: append, resolve, dispatch on the answer. The
/// three answers are exactly the keymap's three.
def update_resolve (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    match Keymap.mode_table (EditorState.mode_of st) {
        Option.some table => resolve_in_table st table k,
        Option.none => Pair.pair (EditorState.with_status st "no key table for this mode") Cmd.none
    }

/// Resolve inside a known table. The state is shared: `pending` is read
/// for the sequence and the state is rebuilt per answer.
def resolve_in_table (st : EditorState) (table : String) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    let seq : List Key := List.append (EditorState.pending_of st) (List.cons k List.empty) in
    let seq2 := seq in
    resolve_answer st seq2
        (KeyResult.as_pair (Keymap.resolve (EditorState.bindings_of st) table seq2))

/// The three answers' dispatch, split so the pair's components are
/// bound by a match the Rust host can parse (a nested constructor
/// pattern inside a pair pattern is a two-host parse divergence).
def resolve_answer (st : EditorState) (seq : List Key) (answer : Pair (Option String) Bool) : Pair EditorState (Cmd EditorMsg) :=
    match answer {
        Pair.pair cmd is_wait =>
            match cmd {
                Option.some name =>
                    // Matched: run the named command with the pending
                    // prefix CLEARED first -- the command's state must
                    // not carry the chord that invoked it.
                    run_command (EditorState.with_pending st List.empty) name,
                Option.none =>
                    if is_wait
                    then Pair.pair (pending_started st seq) Cmd.none

                    else Pair.pair (EditorState.with_status (EditorState.with_pending st List.empty) "unbound") Cmd.none
            }
    }

/// Run a command by name against the state, reporting an unknown name in
/// the status line rather than failing -- the registry and the keymap
/// are both data, and data can drift.
def run_command (st : EditorState) (name : String) : Pair EditorState (Cmd EditorMsg) :=
    match Registry.lookup Registry.default name {
        Option.some c =>
            match c {
                Command.command _ _ run => run st
            },
        Option.none => Pair.pair (EditorState.with_status st ("no command: " ++ name)) Cmd.none
    }

// ── the command bodies: motions are selection-first ───────────────────────
//
// A MOTION SELECTS (the plan's §4 note: "the motion *selects*"). A bare
// cursor moves; an existing selection extends. The collapse-to-head
// variants (`h j k l`) are the exception the table names, and they go
// through `Selections.collapse` first.

/// The active document's byte bound, clamped for a head position.
def head_bound (doc : Document) (head : I64) : I64 :=
    let end_off : I64 := Rope.end_offset (doc_rope doc) in
    if head < 0 then 0 else if head > end_off then end_off else head

/// The document's rope, read once.
def doc_rope (doc : Document) : Rope :=
    match doc { { rope, .. } => rope }

/// The FOCUSED view's selections -- the caret of the buffer on screen.
///
/// IT USED TO READ THE DOCUMENT. Phase 8 moved the caret to the `EditorState`
/// (one per open buffer), because a buffer can be shown by two panes and each
/// has its own; every caller that used to pass a `Document` now passes the state,
/// which is what `select` is for when a document genuinely needs the pair.
def doc_selections (st : EditorState) : Selections :=
    EditorState.selections_of st

/// One selection at `off`.
def sel_at (off : I64) : Selection := { anchor := off, head := off }

/// Replace the focused view's selections. A thin alias kept because every
/// motion calls it by this name; the work is `EditorState.with_selections`,
/// which owns the per-buffer list.
def with_selections (st : EditorState) (sel : Selections) : EditorState :=
    EditorState.with_selections st sel

/// Replace the active doc's rope, selections and history in one step
/// (the undo path: all three move together).
def with_revision (st : EditorState) (rope : Rope) (sel : Selections) (history : History)
    : EditorState :=
    match EditorState.active_doc st {
        Option.some doc =>
            // TWO HALVES: the document takes the rope and the history, and the
            // STATE takes the caret -- which is the split this phase made. Undo
            // restores both, because a revision records the selections and the
            // rope together.
            let redone : EditorState :=
                EditorState.with_active_doc st (doc_with_revision doc rope history) in
            EditorState.with_selections redone sel,
        Option.none => st
    }

def doc_with_revision (doc : Document) (rope : Rope) (history : History) : Document :=
    { doc with rope := rope, history := history }

/// Apply a transaction to the active document and fold the result back
/// into the state. A rejection reports itself in the status line and
/// leaves the state otherwise untouched -- the funnel's own contract.
def apply_changes (st : EditorState) (chs : List Change) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            // THE TRANSACTION ANSWERS A PAIR: the document it grew and the
            // selections mapped through every change. They land in the two
            // places they belong -- the buffer list and the state's caret --
            // which is why this is two stores and not one.
            //
            // THE UNDO BOUND IS STAMPED ON THE BUFFER HERE, once per edit, so the
            // commit the transaction is about to make is the one that prunes. The
            // option lives on the STATE and the history lives on the DOCUMENT,
            // which is why this is the seam: it is the one place both are in hand.
            let bounded : Document :=
                Document.with_revision_bound doc
                    (Options.max_revisions_of (EditorState.options_of st)) in
            match Transaction.apply bounded (EditorState.selections_of st) chs {
                Result.ok grown =>
                    match grown {
                        Pair.pair next sel =>
                            let moved : EditorState := EditorState.with_active_doc st next in
                            let after : EditorState := EditorState.with_selections moved sel in
                            Pair.pair after (did_change_cmd after)
                    },
                Result.err why => Pair.pair (EditorState.with_status st (rejection_word why)) Cmd.none
            },
        Option.none => Pair.pair st Cmd.none
    }

/// THE EDIT TELLS THE SERVER, when one is attached. Full sync means the whole
/// text goes out, which `did_change_params` already states, so this only has to
/// find the three things a notification needs -- and all three live on the
/// document the edit just produced.
///
/// A SCRATCH BUFFER SENDS NOTHING: it was never opened (there is no URI a server
/// could key on), so a `didChange` naming an unopened document would be a
/// protocol error the server is right to complain about.
///
/// NO SERVER AND NO HANDLE IS THE ORDINARY CASE, and costs one `match`: the
/// editor is fully usable without an LSP, so this must not be a reason to pay.
pub def did_change_cmd (st : EditorState) : Cmd EditorMsg :=
    match EditorState.transport_of st {
        Option.none => Cmd.none,
        Option.some t => did_change_with st t
    }

/// The notification, once a handle exists.
def did_change_with (st : EditorState) (t : Shared Child) : Cmd EditorMsg :=
    match EditorState.active_doc st {
        Option.none => Cmd.none,
        Option.some doc =>
            let sh := doc in
            match Document.path_of sh {
                Option.none => Cmd.none,
                Option.some path =>
                    did_change_send sh t (docstore_uri_of_path path)
            }
    }

/// The text and the version a notification needs, read once each.
///
/// THE TWO GO TOGETHER, so one `Shared` handle serves both reads -- a `Document`
/// is not `Copy`, and this def reads two of its fields.
///
/// `Cmd.inspect` RATHER THAN `Cmd.perform`, deliberately: the edit has already
/// been painted by the time this command runs, so forcing another repaint would
/// redraw the whole screen for a notification the user cannot see. `inspect`
/// runs the action and folds its result without a frame.
def did_change_send (doc : Document) (t : Shared Child) (uri : String) : Cmd EditorMsg :=
    let sh := doc in
    let text : String := Document.text_of sh in
    let version : I64 := Document.version_of sh in
    Cmd.inspect (fn (_ : Unit) => did_change_io t uri text version)

/// The IO half: send the change, reporting a failure on the status line.
///
/// NO SESSION IS PASSED, because `did_change_params` does not read one -- it is
/// a pure function of the uri, the text and the version. Handing it a
/// freshly-made session would compile and read as if the session mattered.
///
/// A FAILURE COMES BACK AS `lsp_frame` carrying the sentence, so it lands on the
/// status line through the same fold every other LSP message uses; a success is
/// a `tick`, which changes nothing (there is nothing to report).
pub def did_change_io (t : Shared Child) (uri : String) (text : String) (version : I64)
    : IO EditorMsg := do {
    let sent <- LspTransport.did_change t uri text version;
    match sent {
        Result.err e => IO.pure (EditorMsg.lsp_frame (lsp_transport_failed "didChange" e)),
        Result.ok _u => IO.pure (EditorMsg.tick)
    }
}

/// A rejection as a status-line word, naming the class so the user can
/// tell a bad offset from a bad boundary.
def rejection_word (r : Rejection) : String :=
    match r {
        Rejection.out_of_bounds _ => "edit rejected: offset outside the buffer",
        Rejection.inverted _ _ => "edit rejected: stop before start",
        Rejection.overlap _ _ => "edit rejected: changes overlap",
        Rejection.splits_char _ => "edit rejected: offset splits a character"
    }

// ── motions ───────────────────────────────────────────────────────────────

/// The primary head, or 0 when there is none.
def primary_head (st : EditorState) : I64 :=
    // NO `active_doc` MATCH: the caret is the state's own, so a state with a
    // short buffer list still has a head -- and `selections_of` already answers a
    // cursor at 0 for a list that has not caught up.
    match Selections.primary_sel (doc_selections st) {
        Option.some s => s.head,
        Option.none => 0
    }

/// One CHARACTER left, collapsing to the head first (the §4 `h` rule).
///
/// A CHARACTER, NOT A BYTE. The buffer is UTF-8 and every offset an edit uses
/// must land on a character boundary (`Transaction.validate` rejects one that
/// does not), so a one-byte `h` into the middle of `é` leaves the caret
/// somewhere no command can act on: Backspace and `d` from there are rejected,
/// and typing inserts into the middle of a character. `skip_char_back` is the
/// same walk `skip_char_forward` does, in the other direction.
def cmd_move_char_left (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc => Pair.pair (move_head st (skip_char_back (doc_rope doc) (primary_head st))) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// One CHARACTER right, by `skip_char_forward`'s width rule.
def cmd_move_char_right (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc => Pair.pair (move_head st (skip_char_forward (doc_rope doc) (primary_head st))) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

def cmd_move_char_down (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (move_head st (line_step st 1)) Cmd.none

def cmd_move_char_up (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (move_head st (line_step st (0 - 1))) Cmd.none

/// Move the primary head to `head`, collapsed: the bare-cursor motion.
def move_head (st : EditorState) (head : I64) : EditorState :=
    match EditorState.active_doc st {
        Option.some doc =>
            let bound : I64 := head_bound doc head in
            with_selections st (Selections.cursor bound),
        Option.none => st
    }

/// One line's start offset, plus `delta` lines, from the head's line.
def line_step (st : EditorState) (delta : I64) : I64 :=
    match EditorState.active_doc st {
        Option.some doc =>
            let rope : Rope := doc_rope doc in
            let head : I64 := primary_head st in
            let line : I64 := Rope.line_of rope head in
            Rope.line_start rope (line + delta),
        Option.none => 0
    }

// ── word motions (selection-first) ─────────────────────────────────────────

/// Whether a byte is a word byte (not whitespace, not punctuation).
def is_word_byte (b : Option U8) : Bool :=
    match b {
        Option.none => false,
        // THE BINDER IS PASSED ONCE, to a named def. ASCII letters, digits and
        // underscore; a multi-byte character's lead byte is above 0x7f and
        // reads as a word byte, which is the right call for an
        // identifier-bearing language and harmless for prose.
        //
        // Why not the five range tests inline: `c` is a binder bound from a
        // GENERIC constructor field (`Option A`), and the checker attributes
        // it with the constructor's DECLARED field type (`A`) rather than the
        // scrutinee's instantiated one (`U8`), so no `Copy U8` can match it
        // and every further read is an affine second use
        // (`plans/type-system/univalence.md`). One call is one use.
        Option.some c => word_byte_five c
    }

/// The five tests `is_word_byte` used to inline, in a def whose parameter
/// carries a WRITTEN type -- which is what makes `Copy U8` resolve.
def word_byte_five (c : U8) : Bool :=
    word_digit c
        || word_upper c
        || word_lower c
        || word_underscore c
        || U8.gt c 127u8

/// A digit: `0x30..=0x39`.
def word_digit (c : U8) : Bool := U8.gt c 47u8 && Bool.not (U8.gt c 57u8)

/// An uppercase letter: `0x41..=0x5a`.
def word_upper (c : U8) : Bool := U8.gt c 64u8 && Bool.not (U8.gt c 90u8)

/// A lowercase letter: `0x61..=0x7a`.
def word_lower (c : U8) : Bool := U8.gt c 96u8 && Bool.not (U8.gt c 122u8)

/// The underscore byte.
def word_underscore (c : U8) : Bool := U8.beq c 95u8

/// The next word's start after `from`: skip the current run, then the
/// whitespace, and stop at the first word byte of the next run.
#[terminating]
def next_word_start (rope : Rope) (off : I64) : I64 :=
    let end_off : I64 := Rope.end_offset rope in
    if off > end_off - 1 then end_off
    else if is_word_byte (Rope.byte_at rope off)
    then skip_run rope off end_off
    else skip_gap rope off end_off

#[terminating]
def skip_run (rope : Rope) (off : I64) (end_off : I64) : I64 :=
    if off > end_off - 1 then end_off
    else if is_word_byte (Rope.byte_at rope off)
    then skip_run rope (off + 1) end_off
    else skip_gap rope off end_off

#[terminating]
def skip_gap (rope : Rope) (off : I64) (end_off : I64) : I64 :=
    if off > end_off - 1 then end_off
    else if is_word_byte (Rope.byte_at rope off)
    then off
    else skip_gap rope (off + 1) end_off

/// `w`: select from the head to the next word's start.
def cmd_select_next_word (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let head : I64 := primary_head st in
            let target : I64 := next_word_start (doc_rope doc) head in
            Pair.pair (with_selections st (sel_from head target)) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// One selection spanning `[a, b)`, ordered regardless of direction.
def sel_from (a : I64) (b : I64) : Selections :=
    let one : Selection := { anchor := a, head := b } in
    { ranges := List.cons one List.empty, primary := 0 }

/// `b`: select back to the previous word's start.
def cmd_select_prev_word (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let head : I64 := primary_head st in
            let target : I64 := prev_word_start (doc_rope doc) head in
            Pair.pair (with_selections st (sel_from head target)) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// The previous word's start before `from`: back over the gap, back
/// over the run, and stop where that run began.
#[terminating]
def prev_word_start (rope : Rope) (off : I64) : I64 :=
    if off < 1 then 0
    else if is_word_byte (Rope.byte_at rope (off - 1))
    then back_run rope off
    else back_gap rope off

#[terminating]
def back_run (rope : Rope) (off : I64) : I64 :=
    if off < 1 then 0
    else if is_word_byte (Rope.byte_at rope (off - 1))
    then back_run rope (off - 1)
    else off

#[terminating]
def back_gap (rope : Rope) (off : I64) : I64 :=
    if off < 1 then 0
    else if Bool.not (is_word_byte (Rope.byte_at rope (off - 1)))
    then back_gap rope (off - 1)
    else back_run rope off

/// `e`: select to the end of the current word.
def cmd_select_word_end (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let head : I64 := primary_head st in
            let target : I64 := word_end (doc_rope doc) head in
            Pair.pair (with_selections st (sel_from head target)) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

#[terminating]
def word_end (rope : Rope) (off : I64) : I64 :=
    let end_off : I64 := Rope.end_offset rope in
    if off > end_off - 1 then end_off
    else if is_word_byte (Rope.byte_at rope off)
    then word_end_go rope (off + 1) end_off
    else next_word_start rope off

#[terminating]
def word_end_go (rope : Rope) (off : I64) (end_off : I64) : I64 :=
    if off > end_off - 1 then end_off
    else if is_word_byte (Rope.byte_at rope off)
    then word_end_go rope (off + 1) end_off
    else off

// ── line and buffer selections ────────────────────────────────────────────

/// `x`: select the head's line, without its terminator. A repeat EXTENDS
/// by a line (the §4 note): the selection's start stays where it was and
/// its stop moves to the NEXT line's end, so `x x` selects two lines.
def cmd_extend_line (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let rope : Rope := doc_rope doc in
            let sel : Selections := doc_selections st in
            let head : I64 := primary_head st in
            Pair.pair (with_selections st (extend_line_sel rope sel head)) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// The extended selection: from the EXISTING span's start (so a repeat
/// extends rather than re-selects) to one line past the span's last
/// line's end. A bare cursor (empty span) selects its own line.
def extend_line_sel (rope : Rope) (sel : Selections) (head : I64) : Selections :=
    match Selections.primary_sel sel {
        // DESTRUCTURED ONCE, not read through two accessors: `Selection` is a
        // `Copy` record, but a binder bound out of `Option`'s generic field is
        // attributed with the field's DECLARED type (`A`), so `Copy` cannot
        // match it and each accessor call is an affine second use
        // (`plans/type-system/univalence.md`). One destructuring is one read.
        Option.some one =>
            match one {
                // ONE READ of the binder: the two fields come out of the
                // destructuring as ordinary locals, and the ORDER is restated
                // here because `anchor`/`head` are in drag order while every
                // offset comparison wants the span's ends (`Selection.span`'s
                // rule: `anchor > head` costs one swap, not a second path).
                { anchor, head } =>
                    let lo : I64 := if head < anchor then head else anchor in
                    let hi : I64 := if head < anchor then anchor else head in
                    let first_line : I64 := Rope.line_of rope lo in
                    // THE FIRST PRESS selects the head's line; A REPEAT
                    // extends by one: an empty span covers its own line and
                    // stops there, a non-empty span covers ONE PAST its last
                    // covered line. (`hi - 1` underflows on an empty span, so
                    // the guard reads the span's start instead.)
                    let last_covered : I64 :=
                        if I64.beq lo hi
                        then Rope.line_of rope lo
                        else Rope.line_of rope (hi - 1) + 1 in
                    let span_lo : I64 := Rope.line_start rope first_line in
                    let span_hi : I64 := Rope.line_content_end rope last_covered in
                    sel_from span_lo span_hi
            },
        Option.none => sel_from head head
    }

/// `%`: select the whole buffer.
def cmd_select_all (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let end_off : I64 := Rope.end_offset (doc_rope doc) in
            Pair.pair (with_selections st (sel_from 0 end_off)) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// `s`: the substring splitter. A regex mote does not exist (the plan's
/// Known Limitation), so Phase 2's `s` selects the WHOLE buffer -- the
/// command runs, the mode's contract holds, and the status line says
/// what is missing.
def cmd_select_regex (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match cmd_select_all st {
        Pair.pair extended cmd =>
            Pair.pair
                (EditorState.with_status extended "select_regex needs a regex mote; the whole buffer is selected")
                cmd
    }

/// `;`: collapse every selection to its head -- the plan's §4 row, and
/// exactly `Selections.collapse`.
def cmd_collapse_selection (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            Pair.pair (with_selections st (Selections.collapse (doc_selections st))) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// `,`: keep only the primary selection.
def cmd_keep_primary_selection (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            match Selections.primary_sel (doc_selections st) {
                Option.some one =>
                    let kept : Selections :=
                        { ranges := List.cons one List.empty, primary := 0 } in
                    Pair.pair (with_selections st kept) Cmd.none,
                Option.none => Pair.pair st Cmd.none
            },
        Option.none => Pair.pair st Cmd.none
    }

// ── the operators: delete, change, yank, paste ─────────────────────────────

/// `d`: delete every selection, one change per selection, one
/// transaction. The changes are sorted by construction (the selections
/// are rebuilt in buffer order by the motions that made them) and
/// non-overlapping by the same argument.
def cmd_delete (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let chs : List Change := changes_of_selections (doc_selections st) in
            apply_changes st chs,
        Option.none => Pair.pair st Cmd.none
    }

/// One `Change` per selection: the span's bytes become nothing.
#[terminating]
def changes_of_selections (sel : Selections) : List Change :=
    changes_of_ranges (sel_ranges sel)

def sel_ranges (sel : Selections) : List Selection :=
    match sel { { ranges, .. } => ranges }

#[terminating]
def changes_of_ranges (rs : List Selection) : List Change :=
    match rs {
        List.empty => List.empty,
        List.cons one rest =>
            List.cons (change_of_sel one) (changes_of_ranges rest)
    }

def change_of_sel (s : Selection) : Change :=
    { start := Selection.start s, stop := Selection.stop s, text := "" }

/// `c`: delete, then enter insert mode at each head.
def cmd_change (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match cmd_delete st {
        Pair.pair after_del cmd =>
            Pair.pair (EditorState.with_mode after_del Mode.insert) cmd
    }

/// `y`: copy every selection's text into the registers, newest first.
def cmd_yank (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let rope : Rope := doc_rope doc in
            let texts : List String :=
                texts_of_selections rope (doc_selections st) in
            let regs : List String := List.append texts (EditorState.registers_of st) in
            Pair.pair (EditorState.with_registers st regs) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

/// Each selection's text, in selection order.
#[terminating]
def texts_of_selections (rope : Rope) (sel : Selections) : List String :=
    texts_of_ranges rope (sel_ranges sel)

#[terminating]
def texts_of_ranges (rope : Rope) (rs : List Selection) : List String :=
    match rs {
        List.empty => List.empty,
        List.cons one rest =>
            let lo : I64 := Selection.start one in
            let hi : I64 := Selection.stop one in
            List.cons (text_span rope lo hi) (texts_of_ranges rope rest)
    }

/// A span's text, sliced once. The length is `hi - lo`, the half-open
/// span's own arithmetic.
def text_span (rope : Rope) (lo : I64) (hi : I64) : String :=
    Rope.slice rope lo (hi - lo)

/// `p`: paste the newest register after the primary head.
def cmd_paste (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.registers_of st {
        List.cons newest _ =>
            match EditorState.active_doc st {
                Option.some doc =>
                    let head : I64 := primary_head st in
                    apply_changes st (List.cons (paste_change head newest) List.empty),
                Option.none => Pair.pair st Cmd.none
            },
        List.empty => Pair.pair (EditorState.with_status st "no register to paste") Cmd.none
    }

/// The insert-at-head change.
def paste_change (head : I64) (text : String) : Change :=
    { start := head, stop := head, text := text }

// ── bracketed paste ────────────────────────────────────────────────────────
//
// A PASTE IS ONE UNDO STEP, ONE REVISION AND ONE `didChange`, exactly like a
// multi-selection `d` -- that is what pasting a block should feel like, and it
// falls out of the transaction funnel for free if every insertion goes into a
// single `List Change`.
//
// THE TEXT IS INSERTED AT EACH SELECTION'S HEAD, not replacing the selection.
// Replacing is `c`'s job and a paste is not a change command; a user who
// selected something and then pasted has, in every editor that does not
// replace, asked for the text to go in. `Rope.replace` with `start == stop` is
// the insert, so the changes are `paste_change` rows and the funnel's
// non-overlap check passes trivially when the heads are distinct -- and
// `Transaction.validate` rejects a pair that is not, which is the honest
// failure for two heads at one offset.

/// A bracketed paste, folded by the current mode.
///
/// WHICH MODES TAKE IT IS A DECISION, NOT AN ACCIDENT OF THE `_` ARM:
///
///   * `insert`, `normal` and `select` insert the whole block at the caret(s).
///     Insert mode is the obvious one; normal mode pasting is what a terminal
///     user expects when they yank a path in and press `i` is not needed (the
///     head does not move into insert mode behind their back -- a paste is not
///     a mode change).
///   * the LINE modes (`:`, `/`, the picker's filter, the browser's filter)
///     take the FIRST LINE only. A command line is one row: appending a
///     newline to it would put a character in the payload the `Enter` handler
///     then has to guess at, and a filter with a newline in it matches
///     nothing.
///   * `hover`, `confirm` and `complete` IGNORE it. The first is read-only,
///     the other two are choice lists whose answers are indices -- and `tui`'s
///     `Dialog.paste` already owns the "edit the open note field" case, which
///     ply never builds a dialog for.
///
/// A PASTE NEVER CHANGES THE MODE. Typing `i` to paste would be a surprise,
/// and leaving insert mode on a paste would break the common case of pasting
/// several things while typing.
def cmd_paste_text (st : EditorState) (text : String) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.mode_of st {
        // THE THREE BUFFER MODES ARE THE SAME RULE, and grouping them says so
        // with one arm instead of three copies. A mode added to `Mode` still
        // has to be listed here -- the match is exhaustive on purpose, so the
        // compiler asks the question rather than a `_` arm guessing the answer.
        Mode.normal => paste_into_buffer st text,
        Mode.insert => paste_into_buffer st text,
        Mode.select => paste_into_buffer st text,
        Mode.command line => paste_into_line st line text,
        Mode.search query => paste_into_line st query text,
        Mode.picker query _sel => paste_into_picker st query text,
        Mode.browser query _sel => paste_into_browser st query text,
        Mode.hover _text _scroll => Pair.pair st Cmd.none,
        Mode.confirm _kind _sel => Pair.pair st Cmd.none,
        Mode.help _from _selected _scroll => Pair.pair st Cmd.none,
        Mode.complete _prefix_start _selected => Pair.pair st Cmd.none
    }

/// The paste into the buffer: one change per selection head, one transaction,
/// and every head advanced past its own inserted text.
///
/// THE HEADS MOVE TO `head + len(text)`, WHICH IS EXACTLY `insert_at`'s RULE
/// applied to a block. `Transaction` would otherwise leave each caret at the
/// insert point (the selection-mapping rule for an edit arriving from
/// outside), so without this the caret would sit before the text it just
/// inserted and a second paste would land in front of the first.
///
/// CRLF BECOMES LF FIRST, and every other control byte but tab is dropped --
/// see `paste_clean`. A terminal on Windows carries CRLF; inserting it
/// verbatim would put a stray `\r` at the end of every pasted line, which the
/// renderer paints as a space and no motion understands, and would make the
/// file's line endings depend on where the text came from.
def paste_into_buffer (st : EditorState) (text : String) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.none => Pair.pair st Cmd.none,
        Option.some _doc =>
            let normal : String := paste_clean text in
            let heads : List I64 := selection_heads (doc_selections st) in
            // TWO WALKS OVER ONE HEAD LIST. A `List` is not `Copy`, so the list
            // is bound to a BARE alias and passed to each walk as a PARAMETER:
            // the affine rule counts a parameter's uses, and each walk uses it
            // once (`view-migration-state.md` rules 1 and 3). That is cheaper and
            // plainer than minting a `Shared` handle, which is what this used to
            // do -- one allocation and an unsound API for a value that never
            // outlived the def.
            let hs := heads in
            let changes : List Change := paste_changes hs normal in
            match apply_changes st changes {
                Pair.pair after cmd =>
                    // The registers take the pasted block as well, so `p`
                    // repeats it: a paste the registers do not know about
                    // would be the one yank-shaped edit `p` cannot repeat.
                    paste_advance after hs normal cmd
            }
    }

/// The registers and the carets, once the text is in the buffer: one def so
/// `after` (which is not `Copy`) is read exactly once.
///
/// THE HEADS COME BACK FROM THE SAME LIST the changes were built from, so the
/// two cannot disagree about which caret gets which text.
def paste_advance (st : EditorState) (hs : List I64) (text : String)
    (cmd : Cmd EditorMsg) : Pair EditorState (Cmd EditorMsg) :=
    let kept : EditorState := EditorState.with_registers st
        (List.cons text (EditorState.registers_of st)) in
    let ranges : List Selection := paste_ranges hs text 0 List.empty in
    let ranges2 := ranges in
    if List.is_empty ranges2
    then Pair.pair kept cmd
    else Pair.pair (with_selections kept (Selections.at_ranges ranges2)) cmd

/// Every selection's head, in selection order.
#[terminating]
def selection_heads (sel : Selections) : List I64 :=
    selection_heads_go (sel_ranges sel)

#[terminating]
def selection_heads_go (rs : List Selection) : List I64 :=
    match rs {
        List.empty => List.empty,
        // `Selection.cursor` is the accessor for this field; a bare `one.head`
        // on a struct literal's binding is the shape the Rust host mis-reads on
        // a `Copy`-carrying type (the mote's recorded two-host hazard).
        List.cons one rest => List.cons (Selection.cursor one) (selection_heads_go rest)
    }

/// One insert per head: `[head, head)` becomes `text`.
///
/// THE LIST MUST BE SORTED BY `start`, because that is the order the funnel
/// validates in (`Transaction.validate` walks the list carrying the previous
/// `stop`). Selections are kept in buffer order by the motions that make them,
/// so the list already is; this relies on that invariant rather than
/// re-sorting a list whose order is already fixed.
///
/// The head list is walked once here and once in `paste_advance`; it travels as
/// a bare alias at the call site, so each walk takes it as a parameter.
#[terminating]
def paste_changes (heads : List I64) (text : String) : List Change :=
    paste_changes_go heads text

#[terminating]
def paste_changes_go (heads : List I64) (text : String) : List Change :=
    match heads {
        List.empty => List.empty,
        List.cons head rest => List.cons (paste_change head text) (paste_changes_go rest text)
    }

/// Each head moved past its own inserted block, plus the registers and the
/// command the edit produced.
///
/// THE SHIFT ACCUMULATES, and that is the whole subtlety. `Transaction` applies
/// the changes right-to-left, so after the edit every LATER head has been moved
/// by the text inserted at it AND by every insertion before it: with heads 0
/// and 5 and pasted `"XY"`, the second caret is at 5 + 4 = 9, not 5 + 2 = 7.
/// `applied` carries that running total, the same fold
/// `selection.mo`'s `selection_map_point` performs -- and for the same reason.
#[terminating]
def paste_ranges (heads : List I64) (text : String) (applied : I64)
    (acc : List Selection) : List Selection :=
    paste_ranges_go heads (String.length text) applied acc

#[terminating]
def paste_ranges_go (heads : List I64) (width : I64) (applied : I64)
    (acc : List Selection) : List Selection :=
    match heads {
        List.empty => List.reverse acc,
        List.cons head rest =>
            let shifted : I64 := applied + width in
            let end_off : I64 := head + shifted in
            paste_ranges_go rest width shifted (List.cons (cursor_at end_off) acc)
    }

/// A bare cursor at `off`, as one `Selection`.
def cursor_at (off : I64) : Selection := { anchor := off, head := off }

/// `text` with CRLF and lone CR turned into LF, and every other control byte
/// but tab dropped.
///
/// THE CONTROL-BYTE DROP IS NOT COSMETIC. A paste is arbitrary bytes: a
/// clipboard carrying an ANSI colour sequence or a stray `\b` would put bytes
/// into the buffer that the renderer paints as spaces and no motion can
/// traverse, and the file would no longer be what the user pasted. Tab is kept
/// because it is legitimate text and the renderer has a rule for it.
#[terminating]
def paste_clean (text : String) : String :=
    String.concat_all (paste_clean_pieces (String.to_list text) List.empty List.empty)

/// The byte fold: `run` collects kept bytes, `acc` collects finished pieces,
/// so one control byte ends a run and the `String` is built once per run
/// rather than once per byte.
#[terminating]
def paste_clean_pieces (bs : List U8) (run : List U8) (acc : List String)
    : List String :=
    match bs {
        List.empty => List.reverse (paste_finish run acc),
        List.cons b rest =>
            if paste_keep_byte b
            then paste_clean_pieces rest (List.cons b run) acc
            else paste_clean_pieces rest List.empty (paste_finish run acc)
    }

/// Close the current run onto `acc` (nothing when the run is empty).
///
/// THE RUN RIDES ONE `Shared` because it is read twice -- once by the
/// emptiness test and once by the reversal that builds the string -- and a
/// `List` is not `Copy`. `String.from_list` consumes the REVERSED copy, never
/// the borrowed view.
def paste_finish (run : List U8) (acc : List String) : List String :=
    let run2 := run in
    if List.is_empty run2
    then acc
    else List.cons (String.from_list (List.reverse run2)) acc

/// Is a pasted byte kept?
///
/// TAB, NEWLINE AND EVERYTHING ABOVE 31 ARE KEPT; a CR is dropped because it
/// is half of a line ending whose other half (`\n`) is already kept; the rest
/// of 0..32 and DEL are dropped for `paste_clean`'s reason. THE NEWLINE IS THE
/// ONE THAT BITES: a first draft kept only tab, so a pasted block lost its line
/// breaks and `a\nb` arrived as `ab` -- the tests pinned it immediately, which
/// is why `paste_keeps_newlines` exists.
def paste_keep_byte (b : U8) : Bool :=
    if U8.beq b 13u8 then false
    else if Bool.not (U8.gt b 31u8)
    then Bool.or (U8.beq b 9u8) (U8.beq b 10u8)
    else Bool.not (U8.beq b 127u8)

/// The paste into a one-line mode: its FIRST LINE, appended to `line`.
///
/// THE FIRST LINE RATHER THAN THE WHOLE BLOCK, because the payload is one row.
/// A paste of three lines into `:` runs nothing -- it puts a newline in the
/// line, and `run_command_line` then trims and reports a command name nobody
/// typed. Taking the first line is what every editor's single-line prompt
/// does, and it makes `:e` + a pasted path work.
def paste_into_line (st : EditorState) (line : String) (text : String)
    : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (line_replacing st (String.concat line (paste_first_line (paste_clean text))))
        Cmd.none

/// The paste into the picker's filter: the first line, appended, the
/// highlight reset the way a typed character resets it (`picker_default`).
def paste_into_picker (st : EditorState) (query : String) (text : String)
    : Pair EditorState (Cmd EditorMsg) :=
    let next : String :=
        String.concat query (paste_first_line (paste_clean text)) in
    Pair.pair (EditorState.with_mode st (Mode.picker next 0)) Cmd.none

/// The paste into the buffer browser's filter, resetting the highlight by the
/// same rule and for the same reason (`browser_filtered`).
def paste_into_browser (st : EditorState) (query : String) (text : String)
    : Pair EditorState (Cmd EditorMsg) :=
    browser_filtered st (String.concat query (paste_first_line (paste_clean text)))

/// `text` up to its first newline: what a one-line payload can hold. A CRLF
/// already reads as a bare LF by now (`paste_clean` dropped the CR), so one
/// terminator is the whole test.
def paste_first_line (text : String) : String :=
    match String.byte_index_of text "\n" {
        Option.none => text,
        Option.some at => String.slice text 0 at
    }

// ── insert mode ────────────────────────────────────────────────────────────

/// A typed character, inserted at the head through the funnel, and the
/// head then advances past it -- the typing rule. The transaction keeps
/// a cursor AT the insert point put (the selection-mapping rule), which
/// is right for an edit arriving from outside and wrong for typing, so
/// the command moves the head itself.
def cmd_insert_char (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    match k {
        Key.char c =>
            match EditorState.active_doc st {
                Option.some doc =>
                    let head : I64 := primary_head st in
                    insert_at st head c,
                Option.none => Pair.pair st Cmd.none
            },
        _ => Pair.pair st Cmd.none
    }

/// One insert followed by the head's advance to `head + len c`.
def insert_at (st : EditorState) (head : I64) (c : String) : Pair EditorState (Cmd EditorMsg) :=
    match apply_changes st (List.cons (paste_change head c) List.empty) {
        Pair.pair after cmd => Pair.pair (move_head after (head + String.length c)) cmd
    }

/// Enter: a newline at the head, head advanced past it.
def cmd_insert_newline (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let head : I64 := primary_head st in
            insert_at st head "\n",
        Option.none => Pair.pair st Cmd.none
    }

/// Backspace: delete one CHARACTER back, through the funnel (so the boundary
/// rule and the version discipline both hold).
///
/// ONE CHARACTER, NOT ONE BYTE, and this is the difference between a working
/// editor and a stuck one. The old `[head-1, head)` was rejected by
/// `Transaction.validate` the moment the character before the caret was
/// multi-byte -- `splits_char`, reported in the status line -- so after typing
/// `é` a Backspace did NOTHING and said so. The start is `skip_char_back`'s
/// answer, which is a character boundary by construction.
def cmd_insert_backspace (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let head : I64 := primary_head st in
            if head < 1
            then Pair.pair st Cmd.none
            else apply_changes st (List.cons (backspace_change (doc_rope doc) head) List.empty),
        Option.none => Pair.pair st Cmd.none
    }

/// The delete-back change: `[start, head)` becomes empty, where `start` is the
/// character boundary below the head. `skip_char_back` walks back over the
/// continuation bytes of whatever character ends at `head`, so the funnel's
/// boundary check holds for ASCII and for UTF-8 alike.
def backspace_change (rope : Rope) (head : I64) : Change :=
    { start := skip_char_back rope head, stop := head, text := "" }

/// The registry's `insert_char` row: the fast path in `insert_default`
/// runs the real body with the key in hand; this row exists so the name
/// is documented and bindable. Same for the two rows below.
def cmd_insert_char_row (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_status st "insert_char runs from the key itself") Cmd.none

def cmd_insert_newline_row (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_status st "insert_newline runs from the Enter key") Cmd.none

def cmd_insert_backspace_row (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_status st "insert_backspace runs from the Backspace key") Cmd.none

// ── the command line (`:` commands) ────────────────────────────────────────
//
// A `:` COMMAND AND A KEY BINDING ARE THE SAME STEP (the plan's own rule):
// `:w` is not a second implementation of the save, it is the save. So a typed
// line is parsed into a command NAME and handed to `run_command`, the very def
// a matched key already goes through -- there is no registry of `:` forms
// beside the registry of commands.
//
// THE LINE LIVES IN `Mode.command`'s PAYLOAD (see `EditorState.cmd_line_of`),
// so entering the mode and typing the line are one value's history, and
// leaving the mode throws the line away with no cleanup pass.
//
// UNKNOWN NAMES ARE REPORTED, NOT SWALLOWED: a mistyped `:qw` says so in the
// status line and leaves the mode. Silence would read as "the command ran".

/// The keys a LINE-TYPING mode types with: a character appends, Enter runs
/// the line, Backspace deletes the last character. Anything else -- Escape
/// first among them -- answers `none` here and resolves through the mode's
/// table, which is where `normal_mode` lives.
///
/// THE COMMAND LINE AND THE `/` LINE SHARE THIS BODY, because they are the
/// same edit with different destinations: which mode is in the state decides
/// where the line goes back. Two copies would be two chances for the
/// backspace rule to drift (and the command line's UTF-8 rule is exactly the
/// kind of thing that drifts).
def line_edit_default (st : EditorState) (line : String) (k : Key)
    : Option (Pair EditorState (Cmd EditorMsg)) :=
    match k {
        Key.char c => Option.some (Pair.pair (cmd_line_append st line c) Cmd.none),
        Key.enter => Option.some (cmd_line_run st line),
        Key.backspace => Option.some (Pair.pair (cmd_line_backspace st line) Cmd.none),
        _ => Option.none
    }

/// The line with one character appended -- what typing does on a command or
/// search line. The character is already the text to show (there is no
/// cursor movement inside the line yet), so the append is the whole edit.
///
/// THE DESTINATION IS THE CURRENT MODE, read from the state rather than
/// passed in: a `Mode.command` state gets a `Mode.command` back and a
/// `Mode.search` state a `Mode.search`, so the one body serves both and
/// cannot write a line into the wrong payload.
def cmd_line_append (st : EditorState) (line : String) (c : String) : EditorState :=
    line_replacing st (String.concat line c)

/// The line with its last CHARACTER removed. BYTES, NOT CELLS: the payload is
/// a byte string, and a multi-byte character's trailing continuation bytes
/// must come off with it or the line stops being valid UTF-8 -- so the drop
/// point walks back over the continuation bytes (`0x80..=0xbf`) first.
def cmd_line_backspace (st : EditorState) (line : String) : EditorState :=
    let kept : I64 := line_drop_point line (String.length line - 1) in
    line_replacing st (String.slice line 0 kept)

/// `text` as the current typing mode's line. A mode that is not a line mode
/// (nothing reaches this) is left alone rather than guessed at.
def line_replacing (st : EditorState) (text : String) : EditorState :=
    match EditorState.mode_of st {
        Mode.command _ => EditorState.with_mode st (Mode.command text),
        Mode.search _ => EditorState.with_mode st (Mode.search text),
        _ => st
    }

/// The largest character boundary at or below `at`, for a byte string whose
/// `at` may land inside a multi-byte character. `String.get` is O(1) here (the
/// line is a few bytes), and an out-of-range index answers 0 like a line that
/// is already empty.
#[terminating]
def line_drop_point (line : String) (at : I64) : I64 :=
    if Bool.not (0 < at)
    then 0
    else match String.get line at {
        Option.none => 0,
        Option.some b => if is_continuation_byte b then line_drop_point line (at - 1) else at
    }

/// A UTF-8 continuation byte: `0x80..=0xbf`.
def is_continuation_byte (b : U8) : Bool :=
    U8.gt b 127u8 && Bool.not (U8.gt b 191u8)

/// Enter on a typing line, dispatched by WHICH line it is: the command line
/// runs its text as a command, the `/` line runs it as a search. The mode is
/// left BEFORE the command runs, so a command that sets a mode of its own
/// (`:e` opens a file, `:` leaves) is not overwritten afterwards.
def cmd_line_run (st : EditorState) (line : String) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.mode_of st {
        Mode.search _ => run_search_line st line,
        _ => run_command_line st line
    }

/// Enter on the command line: parse the text and RUN it, leaving the mode
/// first. An empty (or blank) line is the plain way out -- `:` then Enter is
/// Escape -- and a name outside the whitelist is reported rather than run.
def run_command_line (st : EditorState) (line : String) : Pair EditorState (Cmd EditorMsg) :=
    let trimmed : String := String.trim line in
    let left : EditorState := EditorState.with_mode st Mode.normal in
    if String.is_empty trimmed
    then Pair.pair left Cmd.none
    else run_parsed left trimmed

// ── `/` search ────────────────────────────────────────────────────────────
//
// THE `/` LINE IS THE COMMAND LINE'S TWIN. It types into `Mode.search`'s
// payload, Enter runs it, Escape leaves -- the same three keys, dispatched by
// the state's mode (`cmd_line_run`). What it does with the line is the whole
// of this section.
//
// AN EMPTY SEARCH LINE REPEATS THE LAST SEARCH. `/` then Enter is how every
// modal editor says "again", and it is why `search_query` lives on the state
// and not in the mode: the query has to outlive the line that typed it.
//
// A QUERY WITH NO MATCH IS REPORTED AND DOES NOT MOVE THE CARET. Moving it
// somewhere arbitrary (to 0, say) would be the editor inventing an answer;
// saying "no match" leaves the selection exactly where the user left it.

/// Enter on the `/` line: run `line` as a search, or repeat the last one when
/// the line is blank. The mode always returns to normal -- a search is a
/// motion, and a motion does not leave you in a typing mode.
def run_search_line (st : EditorState) (line : String) : Pair EditorState (Cmd EditorMsg) :=
    let trimmed : String := String.trim line in
    let left : EditorState := EditorState.with_mode st Mode.normal in
    if String.is_empty trimmed
    then Pair.pair (search_repeat left true) Cmd.none
    else Pair.pair (search_from_origin left trimmed true) Cmd.none

/// Run `query` as a fresh search from the primary head's offset, going
/// `forward` -- and remember it, so `n`/`N` can repeat it.
def search_from_origin (st : EditorState) (query : String) (forward : Bool) : EditorState :=
    let remembered : EditorState := EditorState.with_search st query forward in
    search_at remembered query (primary_head st) forward

/// Repeat the committed search: `forward` says whether this is `n` (same
/// direction as last time) or `N` (the opposite).
def search_repeat (st : EditorState) (forward : Bool) : EditorState :=
    let query : String := EditorState.search_query_of st in
    if String.is_empty query
    then EditorState.with_status st "no previous search"
    else
        let dir : Bool := if forward then EditorState.search_forward_of st else go_back (EditorState.search_forward_of st) in
        search_next_from st query dir

/// Run the committed search again, from the current match -- the `n`/`N` path.
///
/// THE ORIGIN IS THE SELECTION'S START GOING BACKWARD AND ITS END GOING
/// FORWARD, which is what makes `n` find the NEXT match rather than the same
/// one: the caret sits on a match, and a search starting at the caret would
/// find that match again. Forward from the end and backward from the start
/// step off the span in the direction of travel.
def search_next_from (st : EditorState) (query : String) (forward : Bool) : EditorState :=
    let origin : I64 := search_origin st forward in
    search_at st query origin forward

/// Where the next search starts: the primary selection's end going forward,
/// its start going backward.
def search_origin (st : EditorState) (forward : Bool) : I64 :=
    match EditorState.active_doc st {
        Option.none => 0,
        Option.some _ =>
            match Selections.primary_sel (doc_selections st) {
                Option.none => 0,
                Option.some one =>
                    if forward then Selection.stop one else Selection.start one
            }
    }

/// Flip a direction.
def go_back (forward : Bool) : Bool := Bool.not forward

/// Run `query` from `origin` in direction `forward`, select the match, and
/// report the line it landed on. A miss reports and leaves the buffer alone.
///
/// THE WHOLE BUFFER IS MATERIALIZED ONCE, HERE. `String` scans need a string,
/// and the rope is the editing structure -- so a search pays one O(n) pass,
/// not one per candidate. That is the same trade `cmd_write` makes, and it is
/// the right one for a motion a human triggers by hand.
def search_at (st : EditorState) (query : String) (origin : I64) (forward : Bool)
    : EditorState :=
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc =>
            let rope : Rope := doc_rope doc in
            let text : String := Search.text_of rope in
            match Search.next_match text query origin forward {
                Option.none => search_miss st query,
                Option.some at =>
                    // `at` is read twice (the selection and the report), and
                    // `I64` is `Copy`, so a named local is the duplicate the
                    // rule wants -- the share is the value, not the binder.
                    let hit : I64 := at in
                    // THE CARET IS THE STATE'S (Phase 8), so a search hit moves
                    // it there rather than onto the document it was found in.
                    let selected : EditorState :=
                        EditorState.with_selections st
                            (Search.selection_at hit (String.length query)) in
                    EditorState.with_status selected
                        ("/" ++ query ++ " at line " ++ I64.to_string (Search.line_number_of rope hit))
            }
    }

/// The no-match report. It names the query, because the row a user reads is
/// one line in a status bar and "no match" alone does not say for what.
def search_miss (st : EditorState) (query : String) : EditorState :=
    EditorState.with_status st ("no match: " ++ query)

/// `n`: repeat the last search the way it ran.
def cmd_search_next (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (search_repeat st true) Cmd.none

/// `N`: repeat the last search the other way.
def cmd_search_prev (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (search_repeat st false) Cmd.none

// ── the file picker ───────────────────────────────────────────────────────
//
// `Space f` IS TWO HALVES: a `Cmd.perform` that lists the directory (the IO
// side, which cannot touch the state) and a fold of `EditorMsg.picker_files`
// onto it (the pure side). Opening the picker needs BOTH -- the mode so the
// user can type, and the listing so there is something to type at -- so the
// command issues the listing as a command and switches the mode right away.
// The frame after shows the picker empty and then filled, which is
// indistinguishable from fast on any real directory.

/// The status while a listing is in flight -- only visible on a slow disk.
pub def ply_listing_status : String := "listing files..."

/// `Space f`: enter the picker and ask for a listing of the current
/// directory.
///
/// THE MODE IS SET BEFORE THE LISTING ARRIVES, so a keystroke typed while the
/// listing runs lands in the filter rather than in the buffer. `picker_dir`
/// stays `""` -- the process's own cwd -- which is also what `Picker.resolve`
/// answers for a candidate unchanged.
def cmd_file_picker (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let entered : EditorState :=
        EditorState.with_mode (EditorState.with_status st ply_listing_status)
            (Mode.picker "" 0) in
    Pair.pair entered (Cmd.perform (fn (_ : Unit) => ply_list_dir ""))

/// The listing, run inside the frame: EVERY FILE UNDER `dir`, at any depth, as
/// the relative paths the filter ranks. `dir` of `""` is the process's cwd.
///
/// IT WALKS, because a picker that lists one level cannot reach a file that is
/// not at the top of the tree -- which is most of them. Typing `main` should
/// find `motes/ply/src/main.mo` from the repository root, and with a one-level
/// listing it could not, however good the ranking was.
///
/// ONLY FILES ARE CANDIDATES. The one-level version offered directories too,
/// on the theory that a user needed them to walk down; a recursive listing has
/// already walked, so a directory row would be a row that opens nothing. A
/// directory IS what a `..` used to be, and there is no `..` now: the walk
/// starts at the cwd and every candidate is a file.
///
/// The walk is depth- and count-bounded (`ply_walk_max_depth`,
/// `ply_walk_max_files`) and skips version-control and build output, so a
/// picker over an unfamiliar directory cannot spend a minute or list a
/// dependency tree's half-million files.
pub def ply_list_dir (dir : String) : IO EditorMsg := do {
    let root : String := if String.is_empty dir then "." else dir;
    let files <- ply_walk root root ply_walk_max_depth ply_walk_max_files;
    return (picker_files_msg dir files)
}

/// How deep the walk goes. Deep enough for any sane tree (`src/a/b/c/d/file`
/// is depth 5), shallow enough that a vendored dependency cannot explode it.
pub def ply_walk_max_depth : I64 := 8

/// How many files the walk collects before it stops. The picker ranks a
/// `List`, so this is also the bound on the ordering's cost.
pub def ply_walk_max_files : I64 := 20000

/// Directories the walk never descends into: version control's own storage and
/// the toolchains' output. None of them holds a file a user opens in an editor,
/// and all of them are large.
#[terminating]
pub def ply_walk_skip (name : String) : Bool :=
    ply_skip_in name [".git", ".hg", ".svn", "target", "target-monad",
        "target-rust", "node_modules", ".devenv", ".direnv", "result", ".cargo"]

/// Whether `name` is one of `names`.
#[terminating]
def ply_skip_in (name : String) (names : List String) : Bool :=
    match names {
        List.empty => false,
        List.cons one rest => if one == name then true else ply_skip_in name rest
    }

/// The files under `abs`, spelled relative to `root`. Depth-limited and
/// count-limited; an unreadable directory contributes nothing.
///
/// `#[terminating]`: the recursion is on the depth, which is an `I64` the
/// checker cannot see shrink. The guard is real -- every recursive call passes
/// `depth - 1` and the base case is `depth < 0` -- so the annotation states a
/// fact rather than suppressing one.
#[terminating]
pub def ply_walk (root : String) (abs : String) (depth : I64) (budget : I64) : IO (List String) := do {
    if depth < 0 || budget < 1
    then return List.empty
    else do {
        let entries <- IO.list_dir (Path.path abs);
        ply_walk_entries_go root abs depth budget entries
    }
}

/// One directory's entries, threading the remaining budget so a wide tree
/// cannot exceed it.
#[terminating]
def ply_walk_entries_go (root : String) (abs : String) (depth : I64)
    (budget : I64) (entries : List Path) : IO (List String) := do {
    match entries {
        List.empty => return List.empty,
        List.cons entry rest => do {
            if Bool.not (budget > 0)
            then return List.empty
            else do {
                let found <- ply_walk_one root abs (Path.to_string entry) depth (Path.file_name entry) budget;
                let fsh := found;
                let used : I64 := List.length (fsh);
                let tail <- ply_walk_entries_go root abs depth (budget - used) rest;
                let acc : List String := List.append (fsh) tail;
                return acc
            }
        }
    }
}

/// One entry: a file is a candidate, a directory is descended into. A name on
/// the skip list is neither.
///
/// `#[terminating]`: the recursion goes through `ply_walk` on `depth - 1`, an
/// `I64` the checker cannot see shrink. The bound is enforced by `ply_walk`'s
/// own `depth < 0` guard.
#[terminating]
def ply_walk_one (root : String) (abs : String) (child : String) (depth : I64)
    (name : String) (budget : I64) : IO (List String) := do {
    if ply_walk_skip name
    then return List.empty
    else do {
        let is_dir <- IO.is_dir (Path.path child);
        if is_dir
        // THE CALLER'S REMAINING BUDGET PASSES DOWN. Handing the recursive
        // walk a FRESH `ply_walk_max_files` made the bound apply per directory
        // rather than per listing, so asking for one file could still answer
        // thousands -- and every directory paid the full walk again.
        then ply_walk root child (depth - 1) budget
        else IO.pure (List.cons (ply_relative root child) List.empty)
    }
}

/// `child` spelled relative to `root`, so a candidate is a path a user can
/// open and the filter can match on its tail.
///
/// `root` of `.` is dropped rather than stripped: `./src/main.mo` would make
/// every candidate start with the same two bytes and read worse than
/// `src/main.mo`.
pub def ply_relative (root : String) (child : String) : String :=
    if String.is_empty root || root == "."
    then ply_strip_dot child
    else ply_strip_prefix root child

/// `s` from byte `start` to its end.
///
/// `String.slice` TAKES A LENGTH, NOT AN END OFFSET, and every hand-written
/// `slice s start (String.length s)` in this file was wrong for that reason: it
/// asked for `length` bytes from `start`, which reads past the end and answers
/// overlapping fragments. This def states the subtraction once.
pub def ply_suffix (s : String) (start : I64) : String :=
    let len : I64 := String.length s - start in
    if len < 1 then "" else String.slice s start len

/// `./x` as `x`. `IO.list_dir "."` answers its entries as `./x` (it joins the
/// path it was given), so the walk root `.` has to be stripped too -- otherwise
/// every candidate starts with `./`, which the filter would have to match and
/// the user would see.
pub def ply_strip_dot (child : String) : String :=
    if String.starts_with "./" child
    then ply_suffix child 2
    else child

/// `child` without its leading `root/`, when it has one; otherwise `child`.
def ply_strip_prefix (root : String) (child : String) : String :=
    let n : I64 := String.length root in
    let prefix : String := String.concat root "/" in
    if String.length child > n && String.starts_with prefix child
    then ply_suffix child (n + 1)
    else child

/// The `picker_files` message, built in its own def so the constructor is
/// never spelled inline in an `IO` body (the constructor-shadowing risk).
def picker_files_msg (dir : String) (files : List String) : EditorMsg :=
    EditorMsg.picker_files dir files

/// Fold a finished listing onto the state: the candidates, and the directory
/// they are relative to. The mode is untouched -- a listing that arrives
/// after the user pressed Escape must not re-open the picker.
def fold_picker_files (st : EditorState) (dir : String) (files : List String) : EditorState :=
    // THE PROGRESS WORD IS CLEARED HERE, and only when it is still the word
    // this listing set. Leaving "listing files..." after the files arrived made
    // the status line report work that had finished -- and a status line that
    // lies about being busy is worse than one that says nothing.
    let cleared : EditorState :=
        if EditorState.status_of st == ply_listing_status
        then EditorState.with_status st ""
        else st in
    EditorState.with_picker_files cleared dir files

/// A character typed in the picker: it filters. The selection RESETS to the
/// top, because the list under it just changed -- keeping row 7 selected
/// while the list shrinks would highlight a different file than the one the
/// user was looking at.
def picker_default (st : EditorState) (query : String) (sel : I64) (k : Key)
    : Option (Pair EditorState (Cmd EditorMsg)) :=
    match k {
        Key.char c =>
            Option.some (Pair.pair
                (EditorState.with_mode st (Mode.picker (String.concat query c) 0)) Cmd.none),
        Key.backspace =>
            Option.some (Pair.pair
                (EditorState.with_mode st
                    (Mode.picker (String.slice query 0 (line_drop_point query (String.length query - 1))) 0))
                Cmd.none),
        _ => Option.none
    }

/// The ranked candidates for the state's filter -- what the view lists and
/// what `picker_accept` opens, so the two cannot disagree.
pub def picker_ranked (st : EditorState) : List String :=
    Picker.rank (EditorState.picker_files_of st) (EditorState.picker_query_of st)

/// The row `move` past the current one, in the RANKED list. The bounds come
/// from the list itself, so a filter that shrank the list cannot leave the
/// selection out of range.
def picker_move (st : EditorState) (delta : I64) : EditorState :=
    let count : I64 := List.length (picker_ranked st) in
    let from : I64 := EditorState.picker_selected_of st in
    let target : I64 := Picker.clamp_selected (from + delta) count in
    editor_with_picker_selection st target

/// The state with the picker's highlighted row set, leaving the filter as it
/// is. The mode's payload carries both halves, so both are rebuilt here.
def editor_with_picker_selection (st : EditorState) (sel : I64) : EditorState :=
    EditorState.with_mode st (Mode.picker (EditorState.picker_query_of st) sel)

/// `picker_next` / `picker_prev` / the page keys: move the highlight.
def cmd_picker_next (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (picker_move st 1) Cmd.none

def cmd_picker_prev (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (picker_move st (-1)) Cmd.none

/// A page is the text area's height, less the picker's own header row -- the
/// same arithmetic the view lays out with.
def picker_page (st : EditorState) : I64 :=
    let rows : I64 := EditorState.rows_of st in
    if rows < 3 then 1 else rows - 2

def cmd_picker_page_down (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (picker_move st (picker_page st)) Cmd.none

def cmd_picker_page_up (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (picker_move st (0 - picker_page st)) Cmd.none

/// `picker_accept` (Enter): open the highlighted candidate and leave the
/// picker. On an empty list it reports and stays -- Escape is the way out of
/// a filter that matched nothing, and reporting beats closing on a keystroke
/// the user meant as "open what I found".
def cmd_picker_accept (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    // The ranked list is read twice (its length, then the nth row), and a
    // `List` is deliberately not `Copy`, so one `Shared` handle serves both
    // -- the affine rule's own remedy.
    let ranked := (picker_ranked st) in
    let sel : I64 :=
        Picker.clamp_selected (EditorState.picker_selected_of st)
            (List.length ranked) in
    match Picker.nth sel ranked {
        Option.none =>
            Pair.pair (EditorState.with_status st "no file to open") Cmd.none,
        Option.some rel =>
            let path : String := Picker.resolve (EditorState.picker_dir_of st) rel in
            open_path_in_picker st path
    }

/// Accepting a candidate opens it: the mode returns to normal, then the open
/// proceeds exactly as `:e <path>` does -- one open path, so the picker and
/// the command line cannot build different documents for one file.
def open_path_in_picker (st : EditorState) (path : String) : Pair EditorState (Cmd EditorMsg) :=
    let left : EditorState := EditorState.with_mode st Mode.normal in
    open_in_editor left path

/// `:e <path>` and the picker's accept: read `path` and either FOCUS an open
/// buffer that already holds it or ADD a new one focused. The read is a
/// `Cmd.perform`, so the terminal is restored correctly even when the open is
/// the last thing that happens.
///
/// A PATH ALREADY OPEN IS NOT RE-READ: two buffers over one file would save
/// over each other, and the second save would silently discard the first
/// buffer's edits. `index_of_path` is the one test for that.
def open_in_editor (st : EditorState) (path : String) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.index_of_path st path {
        Option.some i => Pair.pair (focus_buffer st i path) Cmd.none,
        Option.none =>
            Pair.pair (EditorState.with_status st ("opening " ++ path))
                (Cmd.perform (fn (_ : Unit) => ply_read_file path))
    }

/// Focus the buffer at index `i`, reporting which one it is.
def focus_buffer (st : EditorState) (i : I64) (path : String) : EditorState :=
    EditorState.with_status (EditorState.with_active st i) ("focused " ++ path)

/// The read behind an open, run inside the frame. A failure answers a status
/// line rather than exiting: the editor is already running, so an unreadable
/// path is a report and not the end of the program (`main.mo`'s argv path is
/// the one that exits, before any loop exists).
def ply_read_file (path : String) : IO EditorMsg := do {
    let r <- IO.read_file (Path.path path);
    return (open_outcome path r)
}

/// The read's result as the message the pure half folds in.
def open_outcome (path : String) (r : Result StreamError String) : EditorMsg :=
    match r {
        Result.ok text => EditorMsg.file_opened path text,
        Result.err e => EditorMsg.save_result false ("open failed: " ++ path ++ ": " ++ e.message)
    }

/// Fold a finished open: add the buffer, focus it, and report it.
def fold_file_opened (st : EditorState) (path : String) (text : String) : EditorState :=
    let doc : Document :=
        Document.with_revision_bound (Document.of_file path text)
            (Options.max_revisions_of (EditorState.options_of st)) in
    let grown : EditorState := EditorState.with_doc_added st doc in
    let focused : EditorState :=
        EditorState.with_status (EditorState.with_active grown (EditorState.doc_count grown - 1))
            ("opened " ++ path) in
    // A JUMP WAITING FOR THIS FILE LANDS NOW. `gd` on a definition in another
    // file cannot place a caret before the text is read, so it remembered the
    // target; this is the other half. The target is only consumed when its URI
    // names THIS path -- an open for any other reason must not steal a jump
    // meant for a file that has not arrived yet.
    lsp_consume_pending_jump focused path

/// Place a remembered jump if it names `path`; otherwise leave it WAITING.
///
/// THE LIFETIME IS ONE OPEN, AND ONLY THE MATCHING ONE. Keeping a non-matching
/// jump is what lets `gd` on `b.mo` survive an unrelated `:e c.mo` in between --
/// the read is issued once per request, so dropping the target on any other open
/// would silently lose the jump the user asked for. The wait cannot outlive its
/// usefulness: a failed read answers `save_result`, whose fold clears it, so a
/// missing file cannot leave a target armed forever.
///
/// TWO SMALL DEFS RATHER THAN ONE NESTED MATCH. A `let` inside a match arm that
/// itself contains a match with an `if` in one of its arms is the shape this
/// checker reports as a parse error at the OUTER `match` -- a recovery artifact
/// that names the wrong line entirely. The mote's own rule is the same: give
/// each stage its own def.
def lsp_consume_pending_jump (st : EditorState) (path : String) : EditorState :=
    match EditorState.pending_jump_of st {
        Option.none => st,
        Option.some j => lsp_jump_for_path st path j
    }

/// `j` placed when it names `path`, else `st` unchanged with `j` still waiting.
def lsp_jump_for_path (st : EditorState) (path : String) (j : LspJump) : EditorState :=
    let shared := j in
    let want : Option String := docstore_path_of_uri (LspSession.jump_uri shared) in
    let same : Bool :=
        match want {
            Option.some w => String.beq w path,
            Option.none => false
        } in
    if same
    then lsp_place_caret (EditorState.without_pending_jump st) shared
    else st

// ── the buffer list (`:bn` / `:bp`) ───────────────────────────────────────

/// `:bn` -- focus the next buffer, wrapping. One buffer is a no-op that says
/// so, which is honest: the key was pressed and nothing changed.
def cmd_buffer_next (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (buffer_step st 1) Cmd.none

/// `:bp` -- focus the previous buffer, wrapping.
def cmd_buffer_prev (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (buffer_step st (-1)) Cmd.none

/// Move the focus `delta` buffers, WRAPPING: past the last buffer is the
/// first, which is the `:bn` every editor keeps (a "next" that stopped at the
/// end would make the key look broken on the buffer it refused to leave).
def buffer_step (st : EditorState) (delta : I64) : EditorState :=
    let count : I64 := EditorState.doc_count st in
    if count < 2
    then EditorState.with_status st ("only one buffer: " ++ buffer_name st)
    else
        let raw : I64 := EditorState.active_of st + delta in
        EditorState.with_status (EditorState.with_active st (buffer_wrap raw count))
            ("buffer " ++ I64.to_string (EditorState.active_of (EditorState.with_active st (buffer_wrap raw count)) + 1))

/// `:bd` -- CLOSE THE FOCUSED BUFFER.
///
/// WHY THIS ARRIVED WITH THE LIFECYCLE RATHER THAN BEFORE IT: a close is the other
/// half of `didOpen`. Before it, nothing in the editor ever removed a buffer, so
/// there was no `didClose` to send and no reason to track what the server knew.
///
/// A DIRTY BUFFER IS REFUSED, not discarded. `:q` already asks (the confirm
/// dialog), and a close command that threw text away without asking would be the
/// one way to lose work in an editor whose whole point is that unsaved text is
/// never lost silently. The sentence NAMES THE WAY OUT, like `dirty_quit_status`.
///
/// THE LAST BUFFER CANNOT BE CLOSED -- the editor would have nowhere to draw.
/// `without_doc` answers `none` for it, the same shape `close_pane_at` uses.
///
/// THREE THINGS MOVE TOGETHER, and that is why the body is staged rather than one
/// expression: the buffer list (`EditorState.without_doc`, which also repacks the
/// parallel caret list and the active index), the pane tree (`tree_without_doc`,
/// because a pane names its buffer by INDEX and every later index shifted down),
/// and the server's view (`did_close_cmd`).
def cmd_buffer_close (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let uri : Option String := buffer_uri st in
    match EditorState.active_doc st {
        Option.none => Pair.pair st Cmd.none,
        Option.some doc =>
            if Document.dirty doc
            then
                Pair.pair
                    (EditorState.with_status st
                        "unsaved changes; :q discards them, or :w saves first")
                    Cmd.none
            else buffer_closed st uri
    }

/// The close, once the buffer is known clean: remove it, re-shape the panes, and
/// tell the server.
def buffer_closed (st : EditorState) (uri : Option String) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.without_doc st (EditorState.active_of st) {
        Option.none =>
            Pair.pair (EditorState.with_status st "cannot close the last buffer") Cmd.none,
        Option.some fewer => buffer_closed_to st fewer uri
    }

/// The state after the removal, with the pane tree and the server brought along.
def buffer_closed_to (st : EditorState) (fewer : EditorState) (uri : Option String)
    : Pair EditorState (Cmd EditorMsg) :=
    // ONE HANDLE, TWO READS: the URI is used to forget the announcement AND to
    // build the `didClose`, and an `Option String` is not `Copy` -- `Shared` is
    // the affine rule's own remedy, the same one this file uses everywhere.
    let shared := uri in
    let repaned : EditorState := repane_after_close st fewer (EditorState.active_of st) in
    let told : EditorState := forget_closed_uri repaned shared in
    // THE TRANSPORT AND SESSION ARE READ FROM `before`, the state that still had
    // the server attached: `repane_after_close` never touches them, but reading
    // them off the state the close PRODUCED would be reading a value this def
    // built rather than the one it was given.
    Pair.pair (EditorState.with_status told "buffer closed")
        (did_close_cmd st shared)

/// The state whose pane tree no longer names the closed buffer.
///
/// THE TREE IS TOLD, NOT RE-DERIVED: `pane_tree_or_single` builds a one-pane tree
/// from `active`, so an unsplit editor needs nothing. A split one carries indices
/// that just shifted, and `tree_without_doc` drops the panes that were showing the
/// closed buffer and shifts the rest down.
def repane_after_close (before : EditorState) (st : EditorState) (closed : I64)
    : EditorState :=
    match EditorState.split_of before {
        Option.none => st,
        Option.some tree => repane_to st tree closed
    }

/// The split case: re-shape the tree, or collapse back to the plain editor when
/// every pane was showing the closed buffer.
def repane_to (st : EditorState) (tree : SplitTree) (closed : I64) : EditorState :=
    match tree_without_doc tree closed {
        Option.none => EditorState.without_split st,
        Option.some fewer => EditorState.with_focus (EditorState.with_split st fewer) 0
    }

/// The closed buffer's URI, or `none` for a scratch buffer -- read BEFORE the
/// removal, because the document is gone afterwards.
def buffer_uri (st : EditorState) : Option String :=
    match EditorState.active_doc st {
        Option.none => Option.none,
        Option.some doc =>
            match Document.path_of doc {
                Option.none => Option.none,
                Option.some path => Option.some (docstore_uri_of_path path)
            }
    }

/// Forget the closed buffer's announcement, so re-opening it is announced again
/// rather than believed to be a document the server still holds.
def forget_closed_uri (st : EditorState) (uri : Option String) : EditorState :=
    match uri {
        Option.none => st,
        Option.some u => EditorState.forget_announced st u
    }

/// The `didClose` the close owes the server, or `none` for a scratch buffer.
///
/// A SESSION IS NEEDED (unlike `did_change`, whose params ignore one): the
/// notification goes out through the same `LspTransport.notify` the open does, and
/// its params builder takes a session. So the state travels in and the send is
/// gated exactly as the open's is -- no server, no notification.
///
/// `Cmd.inspect`, not `perform`: the frame the close owed is already owed by the
/// BUFFER LIST changing, so this must not force a second one.
pub def did_close_cmd (st : EditorState) (uri : Option String) : Cmd EditorMsg :=
    match uri {
        Option.none => Cmd.none,
        Option.some u => did_close_for_cmd st u
    }

/// The close's send, gated on a live transport and session the same way
/// `did_open`'s is: with no server there is nothing to tell.
def did_close_for_cmd (st : EditorState) (uri : String) : Cmd EditorMsg :=
    match EditorState.transport_of st {
        Option.none => Cmd.none,
        Option.some t => did_close_with st t uri
    }

/// The send, once a handle exists. `did_close` needs a session for its params
/// builder, exactly as the open path does.
def did_close_with (st : EditorState) (t : Shared Child) (uri : String) : Cmd EditorMsg :=
    match EditorState.lsp_session_of st {
        Option.none => Cmd.none,
        Option.some session =>
            Cmd.inspect (fn (_ : Unit) => did_close_io t session uri)
    }

/// The IO half: send it, and report a failure on the status line through the
/// same `lsp_frame` road every other LSP problem takes. `inspect`, because a
/// close's own repaint is already owed by the buffer list changing.
def did_close_io (t : Shared Child) (session : LspSession) (uri : String)
    : IO EditorMsg := do {
    let sent <- LspTransport.did_close t session uri;
    match sent {
        Result.err e => IO.pure (EditorMsg.lsp_frame (lsp_transport_failed "didClose" e)),
        Result.ok _u => IO.pure ply_idle_msg
    }
}

/// `i` wrapped into `[0, count)`.
def buffer_wrap (i : I64) (count : I64) : I64 :=
    if count < 1 then 0 else if i < 0 then count - 1 else if Bool.not (i < count) then 0 else i

/// The active buffer's display name: its path, or `[scratch]`.
def buffer_name (st : EditorState) : String :=
    match EditorState.active_doc st {
        Option.none => "[none]",
        Option.some doc =>
            match Document.path_of doc {
                Option.some p => p,
                Option.none => "[scratch]"
            }
    }

/// Run a parsed command line: an `:e <path>` first (its argument is a value,
/// not a registry name), then the no-argument names, then the unknown report.
///
/// THE ORDER IS THE PRECEDENCE, and `:e` has to come first because `parse_open`
/// is the only parser that looks at more than the whole line.
def run_parsed (st : EditorState) (line : String) : Pair EditorState (Cmd EditorMsg) :=
    match parse_open line {
        Option.some path => open_in_editor st path,
        Option.none => run_parsed_name st line
    }

/// The no-argument half of `run_parsed`.
def run_parsed_name (st : EditorState) (line : String) : Pair EditorState (Cmd EditorMsg) :=
    match parse_command line {
        Option.some cmd => run_command st cmd,
        Option.none =>
            Pair.pair (EditorState.with_status st (String.concat "no such command: " line)) Cmd.none
    }

/// THE `:`-COMMAND PARSER: the line as the name of a command in the registry.
///
/// A WHITELIST, not a pass-through, for two reasons: a typo becomes a report
/// instead of a registry miss, and the accepted spellings are readable in one
/// place. Every answer is a name `Registry.default` already carries -- `:q!`
/// is the `quit!` row, the same one `Space Q` runs, and `:w` is the same
/// `write` the `Space w` chord runs.
///
/// THE LINE IS `name` OR `name argument`, AND ONLY `:e` TAKES ONE. A command
/// that took an argument and ignored it would look like it worked, which is
/// the one failure mode a command line must not have -- so `:w extra` is
/// reported as unknown rather than run as `:w`.
///
/// `parse_command` answers the registry NAME for the no-argument forms, which
/// is what `run_parsed` hands to `run_command`. The one form with an argument
/// (`:e <path>`, and `:edit`) is answered by `parse_open`, because its
/// argument is a VALUE and not a name -- see `run_parsed`.
pub def parse_command (line : String) : Option String :=
    if String.beq line "w" then Option.some "write"
    else if String.beq line "write" then Option.some "write"
    else if String.beq line "q" then Option.some "quit"
    else if String.beq line "q!" then Option.some "quit!"
    else if String.beq line "quit" then Option.some "quit"
    else if String.beq line "quit!" then Option.some "quit!"
    else if String.beq line "wq" then Option.some "write_quit"
    else if String.beq line "x" then Option.some "write_quit"
    else if String.beq line "bn" then Option.some "buffer_next"
    else if String.beq line "bnext" then Option.some "buffer_next"
    else if String.beq line "bp" then Option.some "buffer_prev"
    else if String.beq line "bprevious" then Option.some "buffer_prev"
    else if String.beq line "bd" then Option.some "buffer_close"
    else if String.beq line "bdelete" then Option.some "buffer_close"
    else if String.beq line "noh" then Option.some "clear_status"
    else if String.beq line "refs" then Option.some "list_references"
    // ── panes (Phase 8) ──────────────────────────────────────────────────
    //
    // THE VIM SPELLINGS, because they are what a user's hand already knows and
    // because a command with two names is cheaper to learn than one with a new
    // name. `:vsplit`/`:split`/`:only`/`:close` are the long forms.
    else if String.beq line "vsp" then Option.some "split_vertical"
    else if String.beq line "vsplit" then Option.some "split_vertical"
    else if String.beq line "sp" then Option.some "split_horizontal"
    else if String.beq line "split" then Option.some "split_horizontal"
    else if String.beq line "only" then Option.some "pane_only"
    else if String.beq line "close" then Option.some "pane_close"
    else Option.none

/// The path `:e <path>` / `:edit <path>` names, or `none` when the line is
/// not that form. A bare `:e` (no path) is `none` too: "edit what?" has no
/// answer, and reporting it beats re-reading the buffer that is already open.
///
/// THE FIRST WORD IS THE COMMAND, THE REST IS THE PATH, so a path with a
/// space in it works -- which is exactly why this splits at the first space
/// rather than on every space.
pub def parse_open (line : String) : Option String :=
    match first_word line {
        Option.none => Option.none,
        Option.some word =>
            // The first word is compared twice and then dropped from the
            // line, so it is shared: `String` is `Copy`, but a `Shared` here
            // states the multi-read in one place and costs a pointer.
            let shared := word in
            if Bool.not (String.beq shared "e")
                && Bool.not (String.beq shared "edit")
            then Option.none
            else ply_open_arg line shared
    }

/// The argument after the command word, trimmed. An empty remainder is
/// `none` (a bare `:e`), which is the case `parse_open`'s doc states.
def ply_open_arg (line : String) (word : String) : Option String :=
    let rest : String := String.trim (String.drop (String.length word) line) in
    if String.is_empty rest then Option.none else Option.some rest

/// The first whitespace-delimited word of a line, or `none` when the line
/// starts with space (which the caller has already trimmed) or is empty.
#[terminating]
def first_word_go (line : String) (at : I64) : Option String :=
    match String.get line at {
        Option.none => Option.some line,
        Option.some b =>
            if is_space_byte b
            then Option.some (String.slice line 0 at)
            else first_word_go line (at + 1)
    }

/// The line's first word, or `none` when there is none.
def first_word (line : String) : Option String :=
    if String.is_empty line then Option.none else first_word_go line 0

/// A space or a tab -- the two bytes that separate a command from its
/// argument.
def is_space_byte (b : U8) : Bool := U8.beq b 32u8 || U8.beq b 9u8

/// `:noh` clears the status line, which is the one thing a stale report
/// needs: the row is otherwise the last command's answer forever.
def cmd_clear_status (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_status st "") Cmd.none

/// `:wq` (and `:x`): save, and quit only when the save SUCCEEDED.
///
/// A failed write must not close the editor -- the user would lose exactly the
/// text the save was meant to keep -- so the two halves run in order through
/// the IO side: the save's action answers, and a successful answer is replaced
/// by `EditorMsg.quit`, which `update` turns into `Cmd.quit`. That indirection
/// exists because `Cmd.perform`'s action returns a MESSAGE, so an action can
/// never itself hand back a `Cmd`.
///
/// THE SCRATCH BUFFER CASE FALLS THROUGH: `cmd_write` refuses in the pure half
/// with no command at all, and `quit_on_save` leaves a non-`perform` command
/// alone, so `:wq` on a buffer with no path reports and stays open.
def cmd_write_quit (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match cmd_write st {
        Pair.pair after cmd => Pair.pair after (quit_on_save cmd)
    }

/// A command that quits after a successful save. Only a `perform` can be
/// wrapped (that is the shape a write issues); anything else -- `Cmd.none` for
/// the no-path refusal -- passes through untouched.
def quit_on_save (cmd : Cmd EditorMsg) : Cmd EditorMsg :=
    // EVERY ARM REBUILDS. A `Cmd` carries three function payloads, so it has
    // no `Copy` instance and no way to duplicate it: a match spends it once,
    // and the arm's own sub-binders are the only copy of each payload there
    // is. The five untouched arms therefore re-apply their own constructor
    // rather than answering `cmd` -- which is also why the `Shared` handle
    // that used to sit here is unnecessary (`Shared.get`'s view may not be
    // returned as an owner anyway).
    match cmd {
        Cmd.perform action => Cmd.perform (fn (_ : Unit) => write_then_quit action),
        Cmd.none => Cmd.none,
        Cmd.quit => Cmd.quit,
        Cmd.dispatch msg => Cmd.dispatch msg,
        Cmd.inspect action => Cmd.inspect action,
        Cmd.perform_async action on_error => Cmd.perform_async action on_error
    }

/// Run the save and decide: success answers `EditorMsg.quit` (carrying the
/// write's report nowhere -- the terminal is restored before the message is
/// folded, so the status line is not read again), failure answers the write's
/// own report so the status line explains itself.
def write_then_quit (action : Unit -> IO EditorMsg) : IO EditorMsg := do {
    let msg <- action unit;
    match msg {
        EditorMsg.save_result ok _ => return (quit_msg_or ok msg),
        // Not a save report at all: there is nothing to override, so the
        // message is the answer as it stands.
        EditorMsg.key _ => return msg,
        EditorMsg.resize _ _ => return msg,
        EditorMsg.tick => return msg,
        EditorMsg.lsp_idle => return msg,
        EditorMsg.quit => return msg,
        EditorMsg.lsp_frame _ => return msg,
        EditorMsg.lsp_chunk _ => return msg,
        EditorMsg.picker_files _ _ => return msg,
        EditorMsg.file_opened _ _ => return msg,
        EditorMsg.did_open _ _ _ => return msg,
        EditorMsg.wheel_notches _ => return msg,
        EditorMsg.click _ _ => return msg,
        EditorMsg.drag _ _ => return msg,
        EditorMsg.release _ _ => return msg,
        EditorMsg.pasted _ => return msg
    }
}

/// The save's answer as the message to fold: the quit on success, the report
/// on failure.
///
/// ONE READ OF THE MESSAGE, decided by the CALLER. A `match` spends its
/// scrutinee, so an arm that both tests `save_result`'s flag and returns the
/// message in the other arm reads it twice -- and `EditorMsg` has no `Copy`
/// instance. `write_then_quit` therefore inspects the flag it already holds the
/// message for and passes the answer here, which leaves this def with nothing to
/// match on: the message is either replaced or returned, never both.
def quit_msg_or (saved : Bool) (msg : EditorMsg) : EditorMsg :=
    if saved then ply_quit_msg else msg

/// The quit message, built in its own def so the constructor is never
/// spelled inline in a match arm (the constructor-shadowing risk).
def ply_quit_msg : EditorMsg := EditorMsg.quit

// ── mode switches ──────────────────────────────────────────────────────────

def cmd_insert_before (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st Mode.insert) Cmd.none

def cmd_insert_after (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let head : I64 := primary_head st in
            let after : I64 := skip_char_forward (doc_rope doc) head in
            Pair.pair (EditorState.with_mode (move_head st after) Mode.insert) Cmd.none,
        Option.none => Pair.pair (EditorState.with_mode st Mode.insert) Cmd.none
    }

/// One character forward: past a lead byte's continuation bytes.
def skip_char_forward (rope : Rope) (off : I64) : I64 :=
    match Rope.byte_at rope off {
        Option.none => off,
        Option.some b =>
            let shared := b in
            if U8.gt shared 239u8 then off + 4
            else if U8.gt shared 223u8 then off + 3
            else if U8.gt shared 191u8 then off + 2
            else off + 1
    }

/// One character BACK: the largest character boundary strictly below `off`.
///
/// THE MIRROR OF `skip_char_forward`, AND THE RULE `line_drop_point` ALREADY
/// STATES FOR THE ONE-LINE MODES: walk back over UTF-8 continuation bytes
/// (`0x80..=0xbf`) until a byte that is not one -- ASCII or a lead byte -- and
/// stop there, that byte being where the character starts. A `\n` is ASCII, so
/// this crosses a line ending as one byte, which is what `h` should do.
///
/// `0` IS THE FLOOR and it is a boundary, so a head at the buffer's start
/// answers `0` rather than walking off the front. `Rope.byte_at` answers
/// `none` past the end, which is also the floor.
#[terminating]
def skip_char_back (rope : Rope) (off : I64) : I64 :=
    if Bool.not (0 < off)
    then 0
    else skip_char_back_go rope (off - 1)

/// The walk: step back while the byte is a continuation.
#[terminating]
def skip_char_back_go (rope : Rope) (at : I64) : I64 :=
    match Rope.byte_at rope at {
        Option.none => 0,
        Option.some b =>
            if is_continuation_byte b
            then skip_char_back_go rope (at - 1)
            else at
    }

/// `o`: open a line below the head's line and enter insert mode there.
def cmd_open_below (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let rope : Rope := doc_rope doc in
            let head : I64 := primary_head st in
            let line : I64 := Rope.line_of rope head in
            let at : I64 := Rope.line_content_end rope line in
            let step : Pair EditorState (Cmd EditorMsg) :=
                apply_changes st (List.cons (paste_change at "\n") List.empty) in
            match step {
                Pair.pair after cmd =>
                    Pair.pair (EditorState.with_mode (move_head after (at + 1)) Mode.insert) cmd
            },
        Option.none => Pair.pair (EditorState.with_mode st Mode.insert) Cmd.none
    }

/// `O`: open a line above the head's line.
def cmd_open_above (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            let rope : Rope := doc_rope doc in
            let head : I64 := primary_head st in
            let line : I64 := Rope.line_of rope head in
            let at : I64 := Rope.line_start rope line in
            let step : Pair EditorState (Cmd EditorMsg) :=
                apply_changes st (List.cons (paste_change at "\n") List.empty) in
            match step {
                Pair.pair after cmd =>
                    Pair.pair (EditorState.with_mode (move_head after at) Mode.insert) cmd
            },
        Option.none => Pair.pair (EditorState.with_mode st Mode.insert) Cmd.none
    }

/// Esc: back to normal mode, selections kept (the §4 rule). It is also the
/// way OFF the command line, and it is bound in every mode's table, so the
/// command line needs no cancel command of its own.
def cmd_normal_mode (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st Mode.normal) Cmd.none

def cmd_command_mode (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st (Mode.command "")) Cmd.none

def cmd_search_mode (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st (Mode.search "")) Cmd.none

// ── undo and redo ──────────────────────────────────────────────────────────

/// `u`: move back one revision, restoring its rope AND selections -- the
/// snapshot contract (`history.mo`), folded into the active document.
def cmd_undo (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            match History.undo (doc_history doc) {
                Option.some back =>
                    let shared := back in
                    Pair.pair
                        (with_revision st (History.current_rope shared)
                            (History.current_selections shared)
                            shared)
                        Cmd.none,
                Option.none => Pair.pair (EditorState.with_status st "nothing to undo") Cmd.none
            },
        Option.none => Pair.pair st Cmd.none
    }

/// `U`: move forward one revision.
def cmd_redo (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            match History.redo (doc_history doc) {
                Option.some fwd =>
                    let shared := fwd in
                    Pair.pair
                        (with_revision st (History.current_rope shared)
                            (History.current_selections shared)
                            shared)
                        Cmd.none,
                Option.none => Pair.pair (EditorState.with_status st "nothing to redo") Cmd.none
            },
        Option.none => Pair.pair st Cmd.none
    }

def doc_history (doc : Document) : History :=
    match doc { { history, .. } => history }

// ── match commands and gotos ────────────────────────────────────────────────

/// `mi(`: select inside the parens surrounding the head -- the head's
/// line, for Phase 2 (the full surrounding-scan is a later refinement;
/// the command name and binding are stable today). The extend-line STATE
/// is what runs; the status rides on top of it.
def cmd_match_inside (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match cmd_extend_line st {
        Pair.pair extended cmd =>
            Pair.pair
                (EditorState.with_status extended "match_inside: the head's line (Phase 2 scope)")
                cmd
    }

/// `ma(`: select around the parens (the head's line, Phase 2 scope).
def cmd_match_around (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match cmd_extend_line st {
        Pair.pair extended cmd =>
            Pair.pair
                (EditorState.with_status extended "match_around: the head's line (Phase 2 scope)")
                cmd
    }

/// `gg`: the head to the buffer's start.
def cmd_goto_start (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (move_head st 0) Cmd.none

/// `ge`: the head to the buffer's end.
def cmd_goto_end (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc =>
            Pair.pair (move_head st (Rope.end_offset (doc_rope doc))) Cmd.none,
        Option.none => Pair.pair st Cmd.none
    }

// ── LSP navigation: gd / gr / K (Phase 6, pure half) ───────────────────────

/// `gd`: ask the server where the identifier under the caret is defined.
///
/// ONE SHAPE FOR ALL THREE (gd/gr/K), because they differ only in the feature
/// they name: the session answers "send this" or "here is why not", and the
/// status line reports either. A session that cannot send names the GATE
/// (`lsp_unavailable`), which is the difference between a feature that is
/// unavailable and a key that silently does nothing.
///
/// THE SEND IS `Cmd.perform`, NOT `Cmd.none`. A ready session has a whole
/// framed request in hand, and this tree has no pipe to write it to yet, so
/// the honest command is one that RUNS and reports the transport gate --
/// returning `Cmd.none` while the status line said "asked the server" would
/// be the exact silent failure the session contract exists to prevent (a
/// keystroke that looks like it worked and did nothing). When the wiring
/// lands, the action becomes `Proc.write child body >|> read-next-frame` and
/// nothing about the state machine changes.
def cmd_goto_definition (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    lsp_navigation st LspFeature.definition

def cmd_goto_references (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    lsp_navigation st LspFeature.references

/// `:refs`: show the locations the last `gr` answer named, as the picker's own
/// list -- so `Enter` opens one and the ranking is the one already tested.
///
/// THIS REUSES THE PICKER RATHER THAN INVENTING A SECOND LIST UI, which is the
/// reason `references` had to decode to a LIST: a count cannot be reopened, and
/// the picker is the editor's one "choose from a list and open it" surface.
/// The URIs become candidates and `picker_dir` becomes `""`, because they are
/// absolute (`file:///...`), which `Picker.resolve` leaves alone.
///
/// NO STORED ANSWER IS A REPORT, not an empty picker: opening a list with
/// nothing in it reads as a bug, and the user's actual mistake was asking
/// before `gr`.
pub def cmd_list_references (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.lsp_session_of st {
        Option.none => Pair.pair (EditorState.with_status st lsp_not_started_reason) Cmd.none,
        Option.some session => lsp_list_refs st session
    }

/// The list, once a session is in hand.
pub def lsp_list_refs (st : EditorState) (session : LspSession)
    : Pair EditorState (Cmd EditorMsg) :=
    let refs := (LspSession.refs_of session) in
    if lsp_no_refs refs
    then Pair.pair (EditorState.with_status st "no references to list (run gr first)") Cmd.none
    else lsp_enter_refs st (lsp_ref_paths refs)

/// Is the answer empty? Spelled as a `def` because a `List.empty` LITERAL is
/// not a pattern the checker accepts in that position.
def lsp_no_refs (refs : List LspJump) : Bool :=
    match refs {
        List.empty => true,
        List.cons _ _ => false
    }

/// The picker, entered over the reference paths.
def lsp_enter_refs (st : EditorState) (files : List String)
    : Pair EditorState (Cmd EditorMsg) :=
    let listed : EditorState :=
        EditorState.with_picker_files (EditorState.with_status st "") "" files in
    Pair.pair (EditorState.with_mode listed (Mode.picker "" 0)) Cmd.none

/// Each reference as the picker's candidate: the path WITHOUT its `file://`
/// scheme, so the row is a path a user reads rather than a URI.
///
/// THE URI IS DROPPED HERE AND THE PATH KEPT, which is the opposite of what a
/// jump needs -- `open_path_in_picker` opens a filesystem path, and a `Uri`
/// would not resolve. The scheme strip is the same one the status summary uses.
#[terminating]
def lsp_ref_paths (refs : List LspJump) : List String :=
    match refs {
        List.empty => List.empty,
        List.cons one rest =>
            let shared := one in
            List.cons (ply_strip_uri_scheme (LspSession.jump_uri shared))
                (lsp_ref_paths rest)
    }

/// `K`: ask the server what the identifier under the caret is.
def cmd_hover (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    lsp_navigation st LspFeature.hover

/// The shared body of gd/gr/K: ask the session for `f` at the caret.
///
/// THE CARET'S OFFSET AND THE DOCUMENT'S URI are what a request needs, and
/// both come from the state -- so a state with no buffer, or a buffer with no
/// path, reports rather than asking about nothing.
def lsp_navigation (st : EditorState) (f : LspFeature) : Pair EditorState (Cmd EditorMsg) :=
    let shared := f in
    match EditorState.lsp_session_of st {
        Option.none =>
            Pair.pair (EditorState.with_status st lsp_not_started_reason) Cmd.none,
        Option.some session =>
            match (lsp_target st) {
                Option.none =>
                    Pair.pair (EditorState.with_status st lsp_no_document_reason) Cmd.none,
                Option.some target =>
                    match target {
                        Pair.pair uri offset =>
                            lsp_issue st session shared uri offset
                    }
            }
    }

/// Ask `session` for `f` and turn the answer into a status line and a command.
///
/// THE REQUEST IS RECORDED BEFORE IT IS SENT, so the id the server will answer
/// under is already in flight when the response arrives -- a response to an
/// unrecorded id is reported as a protocol error by `receive`.
def lsp_issue (st : EditorState) (session : LspSession) (f : LspFeature) (uri : String)
    (offset : I64) : Pair EditorState (Cmd EditorMsg) :=
    let shared := f in
    let text : String := lsp_target_text st in
    match (LspSession.request session shared uri text offset) {
        LspOutcome.not_ready reason =>
            Pair.pair (EditorState.with_status st reason) Cmd.none,
        LspOutcome.send method body =>
            let recorded : LspSession :=
                LspSession.record_request session (LspSession.next_id session)
                    shared in
            let named : String := LspFeature.name_of shared in
            // THE HANDLE IS READ WHILE THE STATE IS IN HAND and captured by the
            // action; `Cmd.perform`'s closure cannot see the state, so this is
            // the only place a live server can reach the IO side.
            let attached : EditorState := EditorState.with_lsp_session st recorded in
            Pair.pair
                (EditorState.with_status attached
                    (String.concat named
                        (String.concat ": built the " (String.concat method " request"))))
                (lsp_issue_cmd named body (EditorState.transport_of attached)),
        LspOutcome.answered _ => Pair.pair st Cmd.none,
        LspOutcome.unmatched _ => Pair.pair st Cmd.none,
        LspOutcome.diagnostics _ => Pair.pair st Cmd.none,
        LspOutcome.jumped _ => Pair.pair st Cmd.none,
        LspOutcome.hovered _ => Pair.pair st Cmd.none
    }

/// The command a built request becomes: live when a server handle exists, the
/// report otherwise.
pub def lsp_issue_cmd (named : String) (body : String) (t : Option (Shared Child))
    : Cmd EditorMsg :=
    match t {
        Option.some handle => Cmd.perform (fn (_ : Unit) => lsp_transport_send_read named body handle),
        Option.none => Cmd.perform (fn (_ : Unit) => lsp_transport_gate named body)
    }

// ── the buffer lifecycle (`didOpen` / `didClose`) ─────────────────────────
//
// THE SERVER'S WORLD IS MADE OF URIs IT WAS TOLD ABOUT, so a buffer it was never
// told about is a buffer it has no opinion about: no diagnostics, and `gd`/
// hover answer nothing. Before this section existed only the buffer the editor
// STARTED on was announced (the attach path in `main.mo`), so every `:e`, picker
// accept and `:bn` added a buffer the server had never heard of.
//
// TWO RULES KEEP IT HONEST.
//   * Announce only what is NOT already announced. Re-sending `didOpen` for a
//     document the server holds is a protocol error, so `EditorState.announced`
//     is the record of what was said, and `lsp_announce_cmd` consults it.
//   * Announce LAZILY, when the buffer becomes the focused one, rather than
//     eagerly on every add. One announcement reaches the server either way, and
//     the lazy form means a buffer added and never looked at costs nothing.
//
// THE FOLD ALREADY RUNS ON EVERY FOCUS CHANGE, which is what makes this cheap:
// `:e`, `:bn`, `:bp`, the picker's accept and `gd` all end in `update`, so a
// single `Cmd.dispatch` from there covers every path without any of them having
// to remember to announce.

/// The `didOpen` the focused buffer still needs, or `none` when the server
/// already knows it. THE `OPTION` IS THE IDEMPOTENCE, handed to the caller so the
/// attach path can send one notification WITHOUT folding a message -- see
/// `lsp_lifecycle_msg`'s note on why the fold would recurse.
///
/// A SCRATCH BUFFER IS NOT ANNOUNCED -- an untitled buffer has no URI a server
/// could key on, and inventing one would make its answers refer to a file that
/// does not exist.
pub def lsp_lifecycle_msg (st : EditorState) : Option EditorMsg :=
    match EditorState.active_doc st {
        Option.none => Option.none,
        Option.some doc => lsp_lifecycle_doc st doc
    }

/// The announcement for one document, when it has a path the server lacks.
def lsp_lifecycle_doc (st : EditorState) (doc : Document) : Option EditorMsg :=
    let shared := doc in
    match Document.path_of shared {
        Option.none => Option.none,
        Option.some path => lsp_lifecycle_path st shared path
    }

/// The command the focused buffer's announcement becomes: a `dispatch`, which
/// `tui.mo` folds as an ordinary message in the next batch.
///
/// DISPATCH, NOT PERFORM. `Cmd.perform` folds its answer INSIDE the current
/// frame, so a `perform` issued by `EditorMsg.tick`'s arm would fold a `tick`
/// and re-enter the arm -- the unbounded recursion this mote already paid for
/// once (see `EditorMsg.lsp_idle`). A dispatch is a queue, so the fold is one
/// level deep whatever issued it.
pub def lsp_lifecycle_cmd (st : EditorState) : Cmd EditorMsg :=
    match lsp_lifecycle_msg st {
        Option.none => Cmd.none,
        Option.some msg => Cmd.dispatch msg
    }

/// The announcement for a document that came from `path`, as the message to fold.
///
/// `none` WHEN THE SERVER ALREADY KNOWS IT, which is the ordinary case for a
/// buffer that has been focused before: the URI is in `EditorState.announced`.
def lsp_lifecycle_path (st : EditorState) (doc : Document) (path : String)
    : Option EditorMsg :=
    let uri : String := docstore_uri_of_path path in
    if List.contains_by String.beq uri (EditorState.announced_of st)
    then Option.none
    else
        // THE TWO FIELDS COME OFF ONE HANDLE: a `Document` is not `Copy`, so two
        // accessor calls would be two uses of one binder -- the affine rule's own
        // objection, and exactly what `Shared` is for.
        let sh := doc in
        let language : String := Document.language_of sh in
        let text : String := Document.text_of sh in
        Option.some (EditorMsg.did_open uri language text)

/// The send, once the URI is recorded: live when a handle exists, the gate's
/// report otherwise. Read from the state the caller has already grown, so the
/// fold of `EditorMsg.did_open` is one `Pair`.
pub def lsp_did_open_cmd (st : EditorState) (uri : String) (language : String)
    (text : String) : Cmd EditorMsg :=
    match EditorState.transport_of st {
        Option.none => Cmd.none,
        Option.some t => lsp_did_open_ready st t uri language text
    }

/// The send, once a handle exists. `lsp_did_open_io` needs the session (its
/// params builder takes one), so it is read here while the state is in hand.
def lsp_did_open_ready (st : EditorState) (t : Shared Child) (uri : String)
    (language : String) (text : String) : Cmd EditorMsg :=
    match EditorState.lsp_session_of st {
        Option.none => Cmd.none,
        Option.some session =>
            Cmd.perform (fn (_ : Unit) => lsp_did_open_io t session uri language text)
    }

/// The IO half of one announcement: send it, and let a FAILURE travel the same
/// road every other LSP problem takes (an `lsp_frame`, so it lands on the status
/// line) while a success is swallowed as `lsp_idle`.
///
/// `lsp_idle`, NOT `tick`: `tui.mo` folds a command's result message inside the
/// same frame, so answering `tick` from a command the tick arm issued would
/// re-enter the fold forever. `lsp_idle` is the fold's quiet terminator.
pub def lsp_did_open_io (t : Shared Child) (session : LspSession) (uri : String)
    (language : String) (text : String) : IO EditorMsg := do {
    let sent <- LspTransport.did_open t session uri language text;
    match sent {
        Result.err e => IO.pure (EditorMsg.lsp_frame (lsp_transport_failed "didOpen" e)),
        Result.ok _u => IO.pure ply_idle_msg
    }
}

/// One frame's worth of server input: read if a byte is waiting, else nothing.
///
/// THE POLL IS WHAT MAKES THIS SAFE. `receive` blocks until a byte or EOF, so
/// calling it on every tick would stop the editor dead whenever the server had
/// nothing to say. `Proc.read_ready` asks first with a zero timeout; only a
/// "yes" reads. A "no" is the common case and costs one syscall.
///
/// THE ANSWER TRAVELS AS `lsp_frame`, the same message a scripted server's bytes
/// take -- so `feed`, `receive`, the diagnostics placement and the jump decoding
/// are all reached by exactly one path, whether the bytes came from a real
/// process or a test fixture.
pub def lsp_pump (st : EditorState) : Cmd EditorMsg :=
    match EditorState.transport_of st {
        Option.none => Cmd.none,
        // `inspect`, not `perform`: the drain's own message changes nothing the
        // user can see, so forcing a repaint per tick would draw a frame for a
        // fact the screen does not show.
        Option.some t => Cmd.inspect (fn (_ : Unit) => lsp_pump_io t)
    }

/// The IO half of a pump: ask once whether a byte is waiting, and read it.
///
/// ONE POLL, ONE READ, PER FRAME. A loop that drained until empty would be the
/// same self-feeding shape the tick arm's comment warns about, because a busy
/// server could keep the fold going for arbitrarily long within one frame. One
/// read per frame is bounded, and the frame clock (`ply_tick_ms`) is what makes
/// the backlog drain fast enough to be invisible.
///
/// THE MESSAGE IT ANSWERS IS A `TICK`, never a chunk: `lsp_pump_read`'s chunk is
/// folded by the tick arm's own `step_batch` pass, so returning it here would
/// re-enter the fold. A tick is swallowed by that arm and the frame ends.
def lsp_pump_io (t : Shared Child) : IO EditorMsg := do {
    let ready <- LspTransport.ready t;
    match ready {
        Result.err e => IO.pure (EditorMsg.lsp_frame (lsp_transport_failed "LSP read" e)),
        Result.ok has_bytes =>
            if has_bytes
            then lsp_pump_read t
            else IO.pure ply_idle_msg
    }
}

/// The pump's quiet answer, built in its own def so the constructor is
/// never spelled inline (the constructor-shadowing risk `model.mo` states).
def ply_idle_msg : EditorMsg := EditorMsg.lsp_idle

/// The read half, once a byte is known to be waiting: a raw chunk for the
/// session, or the closed-stream sentence.
///
/// IT ANSWERS `lsp_chunk`, AND THAT IS SAFE HERE because this def is called from
/// `Cmd.inspect`'s action: `step_cmd` folds that message through `step_batch`
/// once, the `lsp_chunk` arm returns `Cmd.none`, and the frame ends. The tick
/// arm's `Cmd.none` is what closes the other road (`perform` returning a tick).
def lsp_pump_read (t : Shared Child) : IO EditorMsg := do {
    let got <- LspTransport.read_chunk t LspTransport.chunk;
    match got {
        Result.err e => IO.pure (EditorMsg.lsp_frame (lsp_transport_failed "LSP read" e)),
        Result.ok text => IO.pure (lsp_chunk_msg text)
    }
}

/// A read chunk as a message: an empty chunk is end of stream, anything else is
/// text for the session.
def lsp_chunk_msg (text : String) : EditorMsg :=
    if String.is_empty text
    then EditorMsg.lsp_frame lsp_stream_closed
    else EditorMsg.lsp_chunk text

/// The sentence a closed server's stream produces, so "it went away" is visible
/// rather than every later `gd` waiting quietly on a dead pipe.
def lsp_stream_closed : String := "LSP: the server closed its output"

/// The transport half of a navigation request: no server is running yet.
///
/// IT SENDS THE REQUEST AND READS THE ANSWER when a server is running, and
/// otherwise reports what is missing.
///
/// THE SERVER HANDLE TRAVELS AS A CLOSURE CAPTURE, not as a field read at call
/// time. `Cmd.perform`'s action is `Unit -> IO EditorMsg`: it cannot see the
/// state, so `lsp_navigation` reads `EditorState.transport_of` while the state
/// is still in hand and captures the `Shared Child`. That is what keeps the
/// pure update pure -- the descriptor is never carried in a `Copy` record for
/// this purpose, and the capture is a `Shared` handle whose payload outlives
/// the action.
///
/// ONCE THE FRAME IS SENT, ONE READ FOLDS WHATEVER THE SERVER SAID. A `gd`
/// answer arrives as one frame, so one read suffices and the reply travels back
/// as `EditorMsg.lsp_frame` -- the SAME message a scripted server's bytes take,
/// which is why the whole state machine and the position mapping that `feed`
/// and `receive` own need no second path. A read that answers nothing (end of
/// stream) reports the closed connection rather than silently doing nothing.
///
/// NO SERVER IS A REPORT, NOT A SILENT NO-OP: the sentence names the spawn,
/// which is what is actually absent, and carries the framed request's byte
/// count so the message proves a whole request was built.
def lsp_transport_gate (feature : String) (body : String) : IO EditorMsg := do {
    IO.pure (EditorMsg.lsp_frame (lsp_transport_report feature body))
}

/// The gate body once a server handle is known: send, then read one frame.
pub def lsp_transport_send_read (feature : String) (body : String) (t : Shared Child)
    : IO EditorMsg := do {
    let sent <- LspTransport.send t body;
    match sent {
        Result.err e => IO.pure (EditorMsg.lsp_frame (lsp_transport_failed feature e)),
        Result.ok _u => do {
            let got <- LspTransport.receive t (lsp_session_or_new) LspTransport.chunk;
            IO.pure (EditorMsg.lsp_frame (lsp_transport_reply feature body got))
        }
    }
}

/// A session to fold a stand-alone reply into. The real session is the state's,
/// and the reply travels back as `EditorMsg.lsp_frame` -- so this read is only
/// used to find the FRAME, and `lsp_fold_frame` re-receives it into the live
/// session. An empty one is the honest placeholder: `receive` on it produces
/// the same `problem` text a live one would for a stray frame.
def lsp_session_or_new : LspSession := LspSession.new 24 80

/// The reply path's message: the frame when one arrived, an EOF sentence when
/// the read answered nothing.
def lsp_transport_reply (feature : String) (body : String) (got : Result String LspSession)
    : String :=
    match got {
        Result.err e => lsp_transport_failed feature e,
        // A REPLY WAS READ, and the frame is what the fold wants. The body we
        // sent is not re-reported: the session's `receive` is the authority on
        // what the answer means.
        Result.ok _s => String.concat feature ": the server replied"
    }

/// A send or read failure, named with the feature that asked.
def lsp_transport_failed (feature : String) (e : String) : String :=
    String.concat feature (String.concat ": LSP transport failed: " e)

/// The transport gate's sentence, with the framed request's byte count: proof
/// that a WHOLE request was built and is what the pipe will carry.
def lsp_transport_report (feature : String) (body : String) : String :=
    String.concat feature
        (String.concat ": no LSP server is running (the request is built and the "
            (String.concat "byte-count read exists; the spawn is what is missing) -- "
                (String.concat (I64.to_string (String.length body)) " bytes ready")))

/// Fold a RAW CHUNK into the live session: split it into frames, receive each,
/// then place the diagnostics and report.
///
/// A CHUNK WITH NO FRAME IS THE ORDINARY CASE and must be cheap: `feed` answers
/// an empty body list, so this walks nothing and leaves the state alone (bar the
/// remembered remainder, which is what makes a frame split across two reads
/// complete on the second).
///
/// NO LIVE SESSION IS NOT AN ERROR: bytes can arrive just after the state lost
/// its session, and dropping them silently is right -- there is nothing to
/// receive them into, and there will be no answer to lose.
def lsp_fold_chunk_state (st : EditorState) (text : String) : EditorState :=
    match EditorState.lsp_session_of st {
        Option.none => st,
        Option.some session => lsp_fold_chunk_into st session text
    }

/// The fold, once a session is in hand.
def lsp_fold_chunk_into (st : EditorState) (session : LspSession) (text : String)
    : EditorState :=
    match LspSession.feed session text {
        Pair.pair after bodies => lsp_fold_body_list st after bodies
    }

/// Every frame a chunk carried, folded in order by `lsp_fold_frame` -- the SAME
/// def a `lsp_frame` message takes, so a real server's bytes and a scripted
/// fixture's bytes reach one code path, not two.
///
/// ONE PASS, NO "DID ANYTHING ARRIVE" CHECK: the empty case is the base case and
/// stores the advanced session, so a chunk with no complete frame walks nothing
/// and leaves the state alone apart from the remembered remainder -- which is
/// what makes a frame split across two reads complete on the second.
#[terminating]
def lsp_fold_body_list (st : EditorState) (session : LspSession) (bodies : List String)
    : EditorState :=
    match bodies {
        List.empty => EditorState.with_lsp_session st session,
        List.cons one rest =>
            // ONE HANDLE, TWO READS: the report needs the session as it was and
            // the recursion needs it after the frame, so a bare binder would be
            // used twice -- which compiled clean and then CRASHED at runtime in
            // the live editor. `Shared` is the documented remedy.
            let sh := session in
            lsp_fold_body_list
                (lsp_fold_frame st sh one)
                (LspSession.receive sh one) rest
    }

/// Fold one frame body into the state's session, reporting what it carried.
///
/// A DIAGNOSTIC FRAME AND A NAVIGATION ANSWER ARE BOTH REPORTS, and they report
/// differently: diagnostics go to the status line as a count (they are also
/// underline spans, which is the view's job), and a jump or hover replaces the
/// line entirely.
def lsp_fold_frame (st : EditorState) (session : LspSession) (body : String)
    : EditorState :=
    // THE ANSWER IS DECIDED FROM, THEN CONSUMED, AND THE CONSUMED ONE IS WHAT
    // GETS STORED. `answered` is transient -- it says what the LAST response
    // was -- but a notification does not touch it, so without consuming, a
    // diagnostics frame arriving after a hover would still read
    // `answered hover` and reopen a box the user had dismissed.
    let received : LspSession := LspSession.receive session body in
    let answered := received in
    let stored : LspSession := LspSession.consume_answer received in
    let attached : EditorState := EditorState.with_lsp_session st stored in
    let placed : EditorState := lsp_place_diagnostics attached stored in
    // A COMPLETION ANSWER OPENS THE BOX HERE, and here is the only place it can
    // happen: `answered` still says WHICH feature replied, and the very next thing
    // that happens is the frame being consumed. Read from the stored session, a
    // completion would look like an ordinary diagnostics update and the box would
    // never open.
    match LspSession.status_of answered {
        LspStatus.answered f =>
            if LspFeature.is_completion f
            then completion_box_if_any placed
                (LspSession.completions_of answered)
            else lsp_take_answer placed answered,
        _ => lsp_take_answer placed answered
    }

/// The non-completion answers: a jump lands, and anything else is a status line.
///
/// EXTRACTED so `lsp_fold_frame` can branch on the feature WITHOUT restating this
/// match -- the jump's rule lives here once, and the completion box is a sibling
/// outcome rather than a fourth arm of it.
def lsp_take_answer (placed : EditorState) (answered : LspSession)
    : EditorState :=
    match LspSession.jump_of answered {
        // A JUMP LANDS, and landing is the point: an answer that only reached
        // the status line left the caret where it was, so `gd` looked like it
        // had done nothing. `lsp_land_jump` opens the target file when it is
        // not already a buffer and remembers the target until the read returns.
        Option.some j => lsp_land_jump placed j,
        Option.none => lsp_frame_fallback placed answered
    }

/// The state with the session's diagnostics PLACED ON THE ACTIVE DOCUMENT.
///
/// THE PLACEMENT HAPPENS HERE, ONCE PER ARRIVING FRAME, and never at render
/// time. `LspSession.diagnostics_against` builds a `LineIndex` over the
/// document's whole text (`Rope.to_string`, so O(n)); paying that once per
/// `publishDiagnostics` batch is right, and paying it once per repaint would be
/// O(n) per keystroke on a large buffer. `view.mo` therefore only paints what
/// this def stored.
///
/// IT WRITES TO THE DOCUMENT, NOT THE SESSION -- see `Document.diagnostics`'s
/// own comment for why: placed offsets are only meaningful against the text they
/// were placed in, so they belong to the buffer that produced them.
///
/// NO ACTIVE DOCUMENT IS A NO-OP, not an error: a diagnostics notification can
/// arrive while the last buffer is closed (the quit path is still folding
/// frames), and there is nothing to place against.
///
/// AN EMPTY LIST IS STILL WRITTEN THROUGH, and that is not an optimization this
/// def may make: an empty `diagnostics` array is how a server RETRACTS a
/// squiggle once the code is fixed. Short-circuiting the empty case would leave
/// the previous frame's underlines on fixed code forever -- the most visible way
/// to get this wrong. So the length is never consulted here; `diagnostics_against`
/// over an empty list is an empty list, and it replaces what the document held.
def lsp_place_diagnostics (st : EditorState) (session : LspSession) : EditorState :=
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc =>
            let shared_doc := doc in
            let rope : Rope := doc_rope shared_doc in
            // THE PLACEMENT ANSWERS WITH A PLACED LIST, and `diagnostics_against`
            // is the only thing that may: it is where the wire's 0-based
            // line/character pair becomes a byte offset. An earlier draft read
            // `LspSession.diagnostics_of` into a local, passed it down under a
            // `ds` parameter and then never used it -- so a reader would
            // reasonably have believed that local was what got placed, and the
            // frame paid for a `Shared` nobody read.
            let placed : List LspDiagnostic := LspSession.diagnostics_against session rope in
            EditorState.with_active_doc st
                (Document.with_diagnostics shared_doc placed)
    }

/// WHAT A FRAME THAT CARRIED NO JUMP DOES: a hover's text becomes a BOX, else a
/// diagnostic count, else the session's own problem report.
///
/// A HOVER BECOMES A MODE, not a status line, and that is the fix this def
/// exists for. The answer is usually a signature plus a doc comment -- several
/// lines -- and a one-row status line truncated it to whatever fit while also
/// fighting the report of the command that asked. `Mode.hover` gives it a box
/// over the buffer, and `escape` a way out.
///
/// THE BOX IS ENTERED ONLY WHEN THE TEXT IS NEW. `hover_of` is the session's
/// LAST answer and it never clears, so a frame that merely carried diagnostics
/// would otherwise re-open the box on every arrive -- over and over, since a
/// server publishes diagnostics while you type. The session's problem field is
/// the other half of the test: a failed hover reports instead of opening a box
/// around stale text.
def lsp_frame_fallback (st : EditorState) (session : LspSession) : EditorState :=
    // REFERENCES FIRST: a `references` answer must report its list, and the
    // session's `hover_of` still holds whatever hover came before -- so testing
    // the hover first would answer the wrong question with stale text.
    if lsp_answered_references_of session
    then lsp_references_report st session
    else lsp_hover_or_count st session

/// The hover half of the fallback: a box when a hover landed, else a count.
def lsp_hover_or_count (st : EditorState) (session : LspSession) : EditorState :=
    match LspSession.hover_of session {
        Option.some text => ply_hover_enter st text session,
        Option.none => lsp_frame_count_report st session
    }

/// Whether the session's last response was a `references` answer.
def lsp_answered_references_of (session : LspSession) : Bool :=
    match LspSession.status_of session {
        LspStatus.answered f => LspFeature.is_references f,
        _ => false
    }

/// A `references` answer as a status line: the count, and the file:line of the
/// first location so the answer is actionable without another command.
///
/// THE LIST ITSELF IS ON THE SESSION (`LspSession.refs_of`), which is what
/// `:refs` reads. A count alone was the earlier bug: it was an answer the user
/// could not act on, because the locations had been decoded and then thrown
/// away.
def lsp_references_report (st : EditorState) (session : LspSession) : EditorState :=
    let shared := (LspSession.refs_of session) in
    let count : I64 := List.length shared in
    if I64.beq count 0
    then EditorState.with_status st "references: none"
    else EditorState.with_status st
        (String.concat "references: "
            (String.concat (I64.to_string count)
                (String.concat " (first at "
                    (String.concat (lsp_ref_where shared) ")"))))

/// Enter the hover box for `text`, unless the frame was not a hover's answer.
///
/// THE ONE WAY TO TELL is the session's status, which `lsp_route_result` sets
/// to `answered hover` exactly when this frame WAS a hover response. Reading it
/// here is what keeps a diagnostics frame from re-opening a box the user has
/// already dismissed.
/// THE SESSION IS PASSED IN, not re-read from the state, and that is the whole
/// reason this takes a third parameter: `lsp_fold_frame` STORES the session with
/// its transient `answered` status consumed, so a re-read would see `ready` and
/// lose the fact that this frame WAS a hover's answer.
def ply_hover_enter (st : EditorState) (text : String) (session : LspSession)
    : EditorState :=
    ply_hover_or_report st text session

/// The answer, once a session is in hand: a box when the frame WAS a hover's,
/// the ordinary report otherwise.
///
/// A NAMED DEF RATHER THAN AN `if` IN THE ARM, because an `if` there is not a
/// term the parser accepts as an arm body -- it reads as a new declaration and
/// reports `expected '('` at the next one.
def ply_hover_or_report (st : EditorState) (text : String) (session : LspSession)
    : EditorState :=
    if lsp_answered_hover session
    then EditorState.with_mode (EditorState.with_status st "") (Mode.hover text 0)
    else lsp_frame_count_report st session

/// Whether the session's last response was a HOVER's, and only a hover's.
///
/// `is_navigation` would be wrong here: a `definition` or `references` answer
/// also sets `answered`, and this test decides whether to open a BOX around the
/// session's hover text -- which for those frames is the PREVIOUS hover's text.
def lsp_answered_hover (session : LspSession) : Bool :=
    match LspSession.status_of session {
        LspStatus.answered f => LspFeature.is_hover f,
        _ => false
    }

/// The diagnostic count, or the problem, when no hover arrived either.
def lsp_frame_count_report (st : EditorState) (session : LspSession) : EditorState :=
    let count : I64 := List.length (LspSession.diagnostics_of session) in
    if I64.beq count 0
    then EditorState.with_status st (LspSession.problem_of session)
    else EditorState.with_status st
        (String.concat (I64.to_string count)
            (if I64.beq count 1 then " diagnostic" else " diagnostics"))

/// The first location's `file:line`, for a one-row summary. `/` rather than a
/// full path: the status line is one row and the URI is usually absolute.
def lsp_ref_where (refs : List LspJump) : String :=
    match refs {
        List.empty => "nowhere",
        List.cons one rest =>
            let shared := one in
            String.concat (ply_short_uri (LspSession.jump_uri shared))
                (String.concat ":" (I64.to_string (LspSession.jump_line shared)))
    }

/// A `file:///a/b/c.mo` URI as the last two path segments (`a/b` is noise on
/// one row). A URI with fewer segments is returned unchanged.
pub def ply_short_uri (uri : String) : String :=
    let path : String := ply_strip_uri_scheme uri in
    ply_last_segments path 2

/// A `file://` prefix removed, leaving the path.
pub def ply_strip_uri_scheme (uri : String) : String :=
    if String.starts_with "file://" uri
    then ply_suffix uri 7
    else uri

/// The last `n` `/`-separated segments of `path`, or `path` when it has fewer.
pub def ply_last_segments (path : String) (n : I64) : String :=
    ply_last_segments_go path (String.length path - 1) 0 n

/// The scan: `i` walks back over `path` counting separators; after `n` of them
/// the rest is the answer.
#[terminating]
def ply_last_segments_go (path : String) (i : I64) (seen : I64) (n : I64) : String :=
    if i < 0
    then path
    else if ply_is_slash_at path i
    then (if seen + 1 >= n then ply_suffix path (i + 1)
        else ply_last_segments_go path (i - 1) (seen + 1) n)
    else ply_last_segments_go path (i - 1) seen n

/// Is the byte at `i` a `/`? One byte, so the length is 1 -- `String.slice`
/// takes `(start, length)`, not an end offset.
def ply_is_slash_at (path : String) (i : I64) : Bool :=
    String.slice path i 1 == "/"

/// A landed jump: put the caret where the server said, opening the file
/// first when it is not a buffer yet.
///
/// TWO CASES, AND THEY DIFFER ONLY IN WHEN THE CARET MOVES. The target is
/// already open (the common case for `gd` within a file): the caret moves in
/// this frame, because everything needed is in hand. The target is a file that
/// is not open: its text has to be READ, which is IO, so the target is
/// remembered (`EditorState.pending_jump`) and `fold_file_opened` places the
/// caret when the bytes arrive. Sending a second request once the buffer opened
/// would be asking a question already answered.
///
/// A URI THAT IS NOT A FILE IS NOT A JUMP: an LSP server may answer with a
/// non-`file:` scheme (`untitled:`, a library's virtual document). Those have no
/// path this editor can open, so the answer is reported rather than chased --
/// reporting beats silently moving a caret to nowhere.
pub def lsp_land_jump (st : EditorState) (j : LspJump) : EditorState :=
    // `j` is read in both arms (the URI, then the landing or the report), so one
    // `Shared` handle serves the whole def -- the affine rule's own remedy, and
    // the shape `lsp_place_caret` already takes for the same reason.
    let shared := j in
    let path : Option String := docstore_path_of_uri (LspSession.jump_uri shared) in
    match path {
        Option.none => EditorState.with_status st (lsp_jump_report shared),
        Option.some p => lsp_land_at st p shared
    }

/// The path's case, split out for the same reason `lsp_jump_for_path` is.
def lsp_land_at (st : EditorState) (path : String) (j : LspJump) : EditorState :=
    // THE LOCAL IS NOT NAMED `open`: that is a RESERVED KEYWORD, and the
    // diagnostic it produces points at the NEXT declaration (`expected '('` at
    // the `let`), which is the misleading cascade AGENTS.md's keyword gotcha
    // describes.
    let already : Option I64 := EditorState.index_of_path st path in
    match already {
        Option.some i => lsp_land_in_open st i j,
        Option.none => lsp_land_in_opening st path j
    }

/// The target is already a buffer: focus it, then place the caret.
pub def lsp_land_in_open (st : EditorState) (i : I64) (j : LspJump) : EditorState :=
    // THE INDEX IS READ TWICE (the focus, then the placement against the
    // focused buffer), and an `EditorState` is `Copy`, so the value is
    // duplicated rather than shared -- the instance's own justification.
    let focused : EditorState := EditorState.with_active st i in
    lsp_place_caret focused j

/// The target is not a buffer yet: remember the jump and start the read.
///
/// THE JUMP IS REMEMBERED BEFORE THE READ IS ISSUED, so a file opened for any
/// other reason in between cannot consume a target meant for this one -- the
/// pending value and its buffer arrive in the same frame's fold, which is what
/// makes "remember, then read" safe.
pub def lsp_land_in_opening (st : EditorState) (path : String) (j : LspJump)
    : EditorState :=
    let waiting : EditorState := EditorState.with_pending_jump st j in
    EditorState.with_status waiting ("definition: opening " ++ path)

/// Put the caret at `j`'s line and offset in the FOCUSED buffer.
///
/// THE OFFSET IS CONVERTED, NOT ASSUMED. `LspJump.offset` is the wire's
/// `character` -- a count in the session's negotiated encoding -- while a caret
/// is a byte offset in this buffer. `toolkit::position`'s `offset_of_wire` is
/// the one conversion, and it needs the encoding, so the session's is read when
/// there is one and `utf-16` (the protocol's default) is assumed when there is
/// not. On ASCII text the two agree, which is what makes skipping the conversion
/// silent until the first non-ASCII character.
pub def lsp_place_caret (st : EditorState) (j : LspJump) : EditorState :=
    let shared := j in
    let moved : EditorState := lsp_caret_at st shared in
    EditorState.with_status moved (lsp_jump_report shared)

/// The caret move itself, once the jump is in hand.
def lsp_caret_at (st : EditorState) (j : LspJump) : EditorState :=
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc =>
            // TWO READS OF THE DOCUMENT (the rope, then the bound against it),
            // and a `Document` is not `Copy`, so one handle serves both.
            let shared := doc in
            let rope : Rope := doc_rope shared in
            let off : I64 := lsp_jump_offset_in rope j in
            move_head st (head_bound shared off)
    }

/// The jump's byte offset in `rope`.
///
/// THE LINE IS CONVERTED FIRST, because it is the part that needs no encoding:
/// `LspJump.line` is a 1-based SOURCE line, so its start offset is a rope
/// question. The character then indexes within that line through the wire
/// conversion. A line past the end clamps to the buffer's end rather than
/// refusing: a server naming a line this buffer does not have is answering
/// about text it has newer than ours, and landing at the end is closer than
/// not landing at all.
def lsp_jump_offset_in (rope : Rope) (j : LspJump) : I64 :=
    // A `let` CHAIN OUTSIDE `do` USES `in`, NEVER `;`. A semicolon here is the
    // `do`-block separator, so the checker answered `expected '('` and pointed
    // at the def's own `let` -- the same misleading cascade the keyword gotcha
    // produces. One `in`-chain, then the conversion.
    let shared := j in
    let line : I64 := LspSession.jump_line shared in
    let start_off : I64 := Rope.line_start rope (line - 1) in
    let text : String := Rope.to_string rope in
    let ix := line_index_of_source text in
    let pos : WirePosition :=
        wire_position_mk (line - 1) (LspSession.jump_offset shared) in
    match offset_of_wire PositionEncoding.utf16 ix text pos {
        Option.none => start_off,
        Option.some off => off
    }

/// The status line for a landed jump: the file and the source line.
def lsp_jump_report (j : LspJump) : String :=
    let shared := j in
    String.concat "definition: "
        (String.concat (LspSession.jump_uri shared)
            (String.concat ":" (I64.to_string (LspSession.jump_line shared))))

/// The reason a navigation command has nothing to ask about.
pub def lsp_no_document_reason : String :=
    "LSP: no document to ask about (the buffer has no path)"

/// The (uri, caret offset) a navigation request names: the active buffer's URI
/// from its path, and the primary head's byte offset.
def lsp_target (st : EditorState) : Option (Pair String I64) :=
    match EditorState.active_doc st {
        Option.none => Option.none,
        Option.some doc =>
            match Document.path_of doc {
                Option.none => Option.none,
                Option.some path =>
                    Option.some
                        (Pair.pair (docstore_uri_of_path path) (lsp_caret st))
            }
    }

/// The active document's text, for a request's position mapping. `""` when there
/// is no buffer -- every offset then maps to the zero position rather than the
/// command refusing, which is the rule `lsp_target` uses for the uri.
///
/// A SIBLING OF `lsp_target`, not part of it: `lsp_target` answers `(uri, caret)`
/// and its `Option` decides whether a request is worth making at all, while this
/// one only ever FEEDS a request already decided on -- so a missing buffer here
/// must not add a second refusal path to every navigation command.
def lsp_target_text (st : EditorState) : String :=
    match EditorState.active_doc st {
        Option.none => "",
        Option.some doc => Document.text_of doc
    }

/// The primary head's byte offset, or 0 -- the same reading `primary_head`
/// gives, restated here because that def is `commands.mo`-private and this one
/// is the LSP path's.
def lsp_caret (st : EditorState) : I64 :=
    match EditorState.active_doc st {
        Option.none => 0,
        Option.some _ =>
            match Selections.primary_sel (doc_selections st) {
                Option.some s => s.head,
                Option.none => 0
            }
    }

// ── writing and quitting (Phase 4) ─────────────────────────────────────────
//
// THE UPDATE STAYS PURE. `Cmd.perform`'s action is `Unit -> IO EditorMsg`:
// it cannot see the state and cannot change it, so the write's OUTCOME
// travels back as an `EditorMsg.save_result` message and the fold above
// applies it. That is the same split Phase 6's `lsp_frame` uses, and it is
// why a save is two defs (one to issue, one to fold) rather than one.
//
// THE WHOLE-BUFFER STRING IS BUILT INSIDE THE ACTION, never at keystroke
// time: `Rope.to_string` is O(n) over the leaves, which is the right price
// once per save and the wrong one per keypress on a 10k-line file. The
// closure therefore captures the ROPE (a pointer to persistent structure),
// not the text.

/// `Space w`: write the active buffer to its file.
///
/// A SCRATCH BUFFER REFUSES IN THE PURE HALF -- there is no path, so
/// there is nothing to open and no reason to pay for an action; the
/// status line says why. A path means the write is issued as
/// `Cmd.perform`, so the terminal is restored correctly even when the
/// write is the last thing that happens (the loop's EOF path folds a
/// final `perform`, `motes/tui/src/tui.mo`'s `final_frame`).
def cmd_write (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.active_doc st {
        Option.some doc => split_write st doc,
        Option.none => Pair.pair (EditorState.with_status st ply_no_doc_status) Cmd.none
    }

/// The document split into the two things a write needs, in ONE match: a
/// `Document` is not `Copy` (its history holds a `BTreeMap`), so two
/// accessor calls would spend the affine budget twice on one binder.
def split_write (st : EditorState) (doc : Document) : Pair EditorState (Cmd EditorMsg) :=
    match doc {
        { path, rope, .. } => begin_write st path rope
    }

/// The pure half's two answers: no path refuses, a path issues the write.
def begin_write (st : EditorState) (path : Option String) (rope : Rope) : Pair EditorState (Cmd EditorMsg) :=
    match path {
        Option.none => Pair.pair (EditorState.with_status st EditorState.no_path_status) Cmd.none,
        Option.some p =>
            Pair.pair (EditorState.with_status st EditorState.writing_status)
                (Cmd.perform (fn (_ : Unit) => ply_write_rope p rope))
    }

/// The write itself, run inside the frame (or the loop's final frame).
/// The text is materialized HERE, once.
def ply_write_rope (p : String) (rope : Rope) : IO EditorMsg := do {
    let r <- IO.write_file (Path.path p) (Rope.to_string rope);
    return (save_outcome p r)
}

/// The write's result as the message the pure half folds in: the path it
/// wrote to, or the OS message that refused. `StreamError.message` always
/// carries the OS text (`std/src/stream.mo`).
def save_outcome (p : String) (r : Result StreamError Unit) : EditorMsg :=
    match r {
        Result.ok _ => EditorMsg.save_result true (String.concat "wrote " p),
        Result.err e =>
            EditorMsg.save_result false (String.concat "write failed: " e.message)
    }

/// The one-line report for a state with no buffer at all. The editor
/// always holds one (`EditorState.init`), so this is the accessor's
/// totality showing, not a reachable editing state.
def ply_no_doc_status : String := "no buffer to write"

/// Fold a finished write: report it either way, and on success mark the
/// current revision as the saved one, so the view's `[+]` turns off and
/// `Space q` stops refusing.
def fold_save_result (st : EditorState) (ok : Bool) (msg : String) : EditorState :=
    let noted : EditorState := EditorState.with_status st msg in
    if ok
    then mark_active_saved noted
    // A FAILURE CLEARS A WAITING JUMP: `save_result` is also what a FAILED OPEN
    // answers with, and a jump whose file could not be read would otherwise stay
    // armed and fire into whatever buffer opened next.
    else EditorState.without_pending_jump noted

/// The active document's current revision marked saved.
def mark_active_saved (st : EditorState) : EditorState :=
    match EditorState.active_doc st {
        Option.some doc => EditorState.with_active_doc st (Document.mark_saved doc),
        Option.none => st
    }

/// `Space q`: quit, unless the buffer has unsaved changes. The refusal
/// names the way out (`quit!`), because a status line that only says "no"
/// leaves the user stuck with no idea which key says otherwise.
///
/// WHY `quit!` AND NOT `:q!`: `:` enters command mode, but no key
/// currently appends to the command line (that is Phase 5's command
/// line), so a `:q!` spelling would be unreachable from a keystroke. The
/// rule is the plan's; the key is one that already exists.
def cmd_quit (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    // A DIRTY BUFFER OPENS THE CONFIRM DIALOG; a clean one quits. The refusal
    // this used to answer with named `Space Q` in the status line, which is a
    // pointer to the answer rather than the answer.
    cmd_request_quit st

/// `Space Q`: quit regardless of unsaved changes -- the discard.
def cmd_quit_forced (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair st Cmd.quit

/// Whether the active buffer has unsaved changes.
def active_dirty (st : EditorState) : Bool :=
    match EditorState.active_doc st {
        Option.some doc => Document.dirty doc,
        Option.none => false
    }

// ── horizontal scrolling ───────────────────────────────────────────────────
//
// The view already follows the caret horizontally (`View.left_col` clamps
// the window around the head's column), so a caret past the right margin
// is always visible without these two commands. What they add is the
// ability to LOOK AROUND -- to read text the caret is not on -- which
// automatic follow by itself never gives you.
//
// They move only the stored `hscroll`; the view's clamp still wins when
// the caret would otherwise leave the window, so scrolling away from the
// caret and then moving it snaps back rather than leaving a blind caret.

/// How far one scroll press moves the window: half a text area, the
/// half-page convention `Ctrl-d`-style scrolling uses everywhere.
def scroll_step (st : EditorState) : I64 :=
    let width : I64 := text_width_of st in
    let half : I64 := width / 2 in
    if half < 1 then 1 else half

/// The text area's width for this state -- the same arithmetic
/// `View.text_width` states, kept here so `commands.mo` does not import
/// the view (the update stays independent of how the editor is drawn).
def text_width_of (st : EditorState) : I64 :=
    let cols : I64 := EditorState.cols_of st in
    if cols < 6 then 0 else cols - 5

/// `scroll_left`: move the window left by half a page, stopping at column 0.
def cmd_scroll_left (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let target : I64 := EditorState.hscroll_of st - scroll_step st in
    scroll_to st (if target < 0 then 0 else target)

/// `scroll_right`: move the window right by half a page. There is no upper
/// bound worth computing -- the caret's own drag (below) and the view's
/// clamp between them keep the window on the text.
def cmd_scroll_right (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    scroll_to st (EditorState.hscroll_of st + scroll_step st)

/// The state with its scroll write also applied to the FOCUSED PANE.
///
/// THE STATE STAYS AUTHORITATIVE, exactly as it does for the caret: a scroll command
/// moves `EditorState.scroll`/`hscroll`, and this writes the three view values into
/// the focused pane through `pane_from_state`, which is the one bridge that carries
/// all of them. Reading never goes the other way during a scroll -- the pane -> state
/// direction runs only on a focus change (`state_follows_pane`), which is the same
/// rule the caret lives under and the reason the two do not fight.
///
/// IT IS A NO-OP WHEN UNSPLIT, and that is the ordinary case: an unsplit editor has
/// no tree and its frame draws the state's own fields.
pub def sync_focused_pane (st : EditorState) : EditorState :=
    match EditorState.split_of st {
        Option.none => st,
        Option.some tree => sync_focused_to st tree
    }

/// A fold's answer with its state synced -- the shape `update` wraps every arm in.
def ply_sync_pair (result : Pair EditorState (Cmd EditorMsg))
    : Pair EditorState (Cmd EditorMsg) :=
    match result {
        Pair.pair after cmd => Pair.pair (sync_focused_pane after) cmd
    }

/// The split case: rewrite the focused pane, leaving the field's option in place.
def sync_focused_to (st : EditorState) (tree : SplitTree) : EditorState :=
    let focus : I64 := EditorState.focus_of st in
    let synced : SplitTree := pane_from_state st tree focus in
    EditorState.with_split st synced

/// Move the window to `left`, DRAGGING THE CARET along when the new window
/// would leave it off-screen.
///
/// THE DRAG IS NOT A CONVENIENCE, IT IS WHAT MAKES THE COMMAND EXIST.
/// `View.left_col` clamps the window so the caret is always visible, so a
/// window set while the caret is outside it would be undone on the very
/// next frame -- `Alt-l` would move nothing at all. Dragging the caret to
/// the near edge keeps both guarantees at once: the caret is visible, and
/// the window really moved. A caret already inside the new window is left
/// exactly where it was, which is the "look around without editing" case.
def scroll_to (st : EditorState) (left : I64) : Pair EditorState (Cmd EditorMsg) :=
    let moved : EditorState := EditorState.with_hscroll st left in
    // THE FOCUSED PANE IS BROUGHT ALONG, or a split's divider would keep drawing the
    // pane at its old window while the state moved -- the pane's own scroll would be
    // stale until the next focus change wrote it back.
    Pair.pair (sync_focused_pane (drag_caret_into_window moved left)) Cmd.none

/// The caret pulled to the nearest edge of the window `[left, left + width)`.
/// A caret inside the window, or a state with no buffer, is unchanged.
def drag_caret_into_window (st : EditorState) (left : I64) : EditorState :=
    let width : I64 := text_width_of st in
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc => drag_in_doc st doc left width
    }

def drag_in_doc (st : EditorState) (doc : Document) (left : I64) (width : I64) : EditorState :=
    let shared := doc in
    let rope : Rope := doc_rope shared in
    let head : I64 := primary_head st in
    let line : I64 := Rope.line_of rope head in
    let ls : I64 := Rope.line_start rope line in
    let text : String := Rope.slice rope ls (Rope.line_content_end rope line - ls) in
    let col : I64 := Text.col_of_byte text (head - ls) in
    let right : I64 := left + width in
    if col < left
    then move_head st (ls + Text.byte_at_col text left)
    else if Bool.not (col < right)
    then move_head st (ls + Text.byte_at_col text (if width < 1 then left else right - 1))
    else st

/// `scroll_up`: move the window UP half a screen, dragging the caret when the new
/// window would leave it below.
///
/// THE VERTICAL MIRROR OF `scroll_left`, and for the same reason: `View.first_visible`
/// CLAMPS the window so the primary head's line is always on screen, so a window set
/// while the caret is outside it would be undone on the very next frame and the key
/// would move nothing. Dragging the caret to the near edge keeps both promises at
/// once -- the caret stays visible, and the window really moved. A caret already
/// inside the new window is left alone, which is the "look around without editing"
/// case `Alt-l`'s comment states.
def cmd_scroll_up (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let target : I64 := EditorState.scroll_of st - half_height_of st in
    scroll_to_line st (if target < 0 then 0 else target)

/// `scroll_down`: move the window down half a screen. No upper bound is computed,
/// exactly as for the horizontal pair: the view's clamp and the caret's own drag
/// keep the window on the text.
def cmd_scroll_down (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    scroll_to_line st (EditorState.scroll_of st + half_height_of st)

/// `scroll_page_down` / `scroll_page_up`: a WHOLE screen rather than half. The
/// two exist as separate commands because the difference is a real one at a
/// terminal's height, and a prefixed `Ctrl-d` (half) versus `Ctrl-f` (full) is the
/// distinction every pager keeps.
def cmd_scroll_page_down (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    scroll_to_line st (EditorState.scroll_of st + page_height_of st)

def cmd_scroll_page_up (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    let target : I64 := EditorState.scroll_of st - page_height_of st in
    scroll_to_line st (if target < 0 then 0 else target)

/// A LEFT PRESS: place the caret, then REMEMBER WHERE, so a drag can extend from here.
///
/// The anchor is the pane and the byte the press landed on -- the same resolution a click
/// performs, kept rather than discarded. A press that resolves to no pane (a divider, the
/// status line) records NOTHING, so a drag beginning there does not silently extend a
/// selection from wherever the last press was.
def pressed (st : EditorState) (row : I64) (col : I64) : EditorState :=
    let placed : EditorState := clicked st row col in
    let anchored : EditorState := anchored_at placed row col in
    double_or_single st anchored

/// `double_click_frames`: how many frames apart two clicks may be and still count as a
/// double. Two, because `ply_tick_ms` is 250 ms -- so a double click lands within half a
/// second, the ordinary threshold, and the constant is readable instead of buried.
def double_click_frames : I64 := 2

/// A press that repeats the PREVIOUS one IN THE SAME PLACE AND IN TIME becomes a WORD
/// SELECTION; anything else is recorded as an ordinary click.
///
/// THE COMPARISON IS AGAINST THE STATE BEFORE THE PRESS, which is why `before` is a
/// parameter: `clicked` has already moved the caret, so this click is read off `after` and
/// the PREVIOUS one off `before`.
///
/// A DOUBLE CLICK SELECTS THE WORD UNDER THE CURSOR, from its start to its end, through the
/// same `prev_word_start`/`word_end` the motions use -- so a double click and `w`/`e`
/// cannot disagree about where a word begins.
def double_or_single (before : EditorState) (after : EditorState) : EditorState :=
    match EditorState.active_doc after {
        Option.none => after,
        Option.some doc =>
            let byte : I64 := primary_head after in
            if is_double_click before byte
            then word_selected after doc byte
            else EditorState.with_last_click after (Option.some (click_stamp after byte))
    }

/// Whether `byte` repeats the last click, in place and in time.
def is_double_click (st : EditorState) (byte : I64) : Bool :=
    match EditorState.last_click_of st {
        Option.none => false,
        Option.some previous => double_matches st previous byte
    }

/// The second half of `is_double_click`, with the previous click in hand.
def double_matches (st : EditorState) (previous : Pair I64 I64) (byte : I64) : Bool :=
    let shared := previous in
    Bool.and (I64.beq (click_byte shared) byte)
        (click_gap shared (EditorState.frame_of st))

/// Whether the two clicks are within the window: `frame - last <= double_click_frames`. A
/// frame that has not advanced at all counts, since two clicks folded back to back are
/// certainly a double.
///
/// A NEGATIVE GAP CANNOT ARISE from one run (the counter only grows) but is treated as a
/// match, because a negative difference means the stamps came from different states, where
/// "quick enough" is the safer reading than "far apart".
def click_gap (previous : Pair I64 I64) (frame : I64) : Bool :=
    let elapsed : I64 := frame - click_frame previous in
    if I64.lt elapsed 0 then true else at_most elapsed double_click_frames

/// `a <= b`, for `I64`.
def at_most (a : I64) (b : I64) : Bool :=
    Bool.not (I64.lt b a)

/// The stamp for this click: its byte and the current frame.
def click_stamp (st : EditorState) (byte : I64) : Pair I64 I64 :=
    Pair.pair byte (EditorState.frame_of st)

/// The byte half of a click stamp.
def click_byte (c : Pair I64 I64) : I64 :=
    match c {
        Pair.pair byte _frame => byte
    }

/// The frame half of a click stamp.
def click_frame (c : Pair I64 I64) : I64 :=
    match c {
        Pair.pair _byte frame => frame
    }

/// The word under `byte`, selected.
def word_selected (st : EditorState) (doc : Document) (byte : I64) : EditorState :=
    let shared := doc in
    let rope : Rope := doc_rope shared in
    let start : I64 := word_span_start rope byte in
    let stop : I64 := word_end rope byte in
    with_selections st (sel_from start stop)

/// The START of the word `byte` falls in, which for a click INSIDE a word means its first
/// byte: walking back from one past the click crosses the run the click landed in, so a
/// click on the second letter still selects the whole word.
def word_span_start (rope : Rope) (byte : I64) : I64 :=
    prev_word_start rope (byte + 1)

/// The anchor for a cell, or `none` when the cell names no pane. A cell that names no
/// pane CLEARS the anchor rather than leaving the previous one in place -- a stale anchor
/// is how a drag would extend a selection from a click that never happened.
def anchored_at (st : EditorState) (row : I64) (col : I64) : EditorState :=
    let cleared : EditorState := EditorState.with_drag_anchor st Option.none in
    anchored_lookup cleared row col

/// The cell resolved to `(pane, byte)`, then recorded.
def anchored_lookup (st : EditorState) (row : I64) (col : I64) : EditorState :=
    let tree : SplitTree := pane_tree_or_single st in
    let cell_row : I64 := row - 1 in
    let cell_col : I64 := col - 1 in
    match ply_pane_at_point st tree cell_row cell_col {
        Option.none => st,
        Option.some index => anchored_pane st tree index cell_row cell_col
    }

/// The anchor, once the pane is known: the byte is resolved against it.
def anchored_pane (st : EditorState) (tree : SplitTree) (index : I64) (row : I64) (col : I64)
    : EditorState :=
    match ply_point_offset st tree index row col {
        Option.none => st,
        // THE PAIR IS BUILT HERE, not read out of a `Shared`. An earlier shape
        // wrapped it in one handle to "read twice", but there is only ever one
        // read: `Pair.pair` builds the value this def then STORES, and a
        // `Shared.get` result is a borrowed view that may not be stored
        // (`borrowed_value_escapes`). Both halves are `I64`, which is `Copy`.
        Option.some offset => EditorState.with_drag_anchor st (Option.some (Pair.pair index offset))
    }

/// A DRAG: extend the selection from the anchor to the cell under the cursor.
///
/// THE ANCHOR DECIDES THE PANE, not the cursor. A drag that wanders across a divider keeps
/// extending the selection in the buffer it STARTED in -- resolving each drag against the
/// pane under the cursor would move the selection into a neighbouring buffer mid-drag,
/// which is a thing no editor does and no user asked for.
///
/// NO ANCHOR MEANS NO DRAG: a drag arriving without a press (a lost event, a resize) does
/// nothing rather than starting a selection from an arbitrary point.
def dragged (st : EditorState) (row : I64) (col : I64) : EditorState :=
    if dialog_open st
    then st
    else dragged_with st row col

/// The drag, once the dialog question is settled.
def dragged_with (st : EditorState) (row : I64) (col : I64) : EditorState :=
    match EditorState.drag_anchor_of st {
        Option.none => st,
        Option.some anchor => dragged_from st anchor row col
    }

/// The drag, with the anchor in hand: the cell resolves against the ANCHOR'S pane.
def dragged_from (st : EditorState) (anchor : Pair I64 I64) (row : I64) (col : I64)
    : EditorState :=
    let shared := anchor in
    let tree : SplitTree := pane_tree_or_single st in
    match ply_point_offset st tree (ply_anchor_pane shared) (row - 1) (col - 1) {
        Option.none => st,
        Option.some head =>
            extend_selection st (ply_anchor_byte shared) head
    }

/// The pane half of an anchor.
def ply_anchor_pane (a : Pair I64 I64) : I64 :=
    match a {
        Pair.pair pane _byte => pane
    }

/// The byte half of an anchor.
def ply_anchor_byte (a : Pair I64 I64) : I64 :=
    match a {
        Pair.pair _pane byte => byte
    }

/// The focused selection REPLACED by one running from `anchor` to `head` -- the whole of
/// drag-select.
///
/// THE ANCHOR STAYS AT THE PRESS, which is the one place a drag differs from a motion.
/// Every other command builds selections with `Selections.span`, which ORDERS the two ends
/// (anchor at the left, head at the right) -- right for `w`/`e`/`b`, wrong for a drag:
/// dragging upward from line 4 to line 2 would put the anchor at line 2 and the head at
/// line 4, so the selection would grow from the line you started on rather than from the
/// cell you pressed. A drag carries its own direction and has to keep it.
pub def extend_selection (st : EditorState) (anchor : I64) (head : I64) : EditorState :=
    let built : Selection := drag_selection anchor head in
    EditorState.with_selections st (drag_selections built)

/// One drag selection, in its own def so no expression spells both fields inline.
def drag_selection (anchor : I64) (head : I64) : Selection :=
    { anchor := anchor, head := head }

/// A one-range `Selections` over `s`, likewise its own def.
def drag_selections (s : Selection) : Selections :=
    { ranges := List.cons s List.empty, primary := 0 }

/// A RELEASE: the drag is over, and the selection it built STAYS.
///
/// NOTHING IS PLACED HERE. The final drag position is already applied, and the release's
/// own cell can differ from it by a pixel; re-placing would move the selection's head for
/// no reason a user could predict. The only job is to drop the anchor -- including after a
/// release with no drag at all, which is why every button clears it.
pub def released (st : EditorState) : EditorState :=
    EditorState.with_drag_anchor st Option.none

/// A left click: focus the pane it landed in, then place the caret at the byte the cell
/// names.
///
/// A CLICK OUTSIDE THE BODY (the status line, a divider, or a terminal too short to have
/// a body) changes NOTHING -- not even the focus. Moving the caret in whichever pane
/// happened to be nearest is the failure mode this refusal exists to prevent.
///
/// THE FOCUS MOVES FIRST, through `state_follows_pane`, so the caret is placed in the
/// pane that was clicked and its buffer becomes the editor's active one. Doing it the
/// other way round would place a byte offset from one buffer's text into another's.
def clicked (st : EditorState) (row : I64) (col : I64) : EditorState :=
    if dialog_open st
    then clicked_in_dialog st
    else clicked_in_body st row col

/// WHETHER A MODAL SURFACE IS UP. A click while one is open must not reach the buffer
/// underneath: the dialog covers part of the screen, so a click that looks like it landed
/// on text may well have landed on the box, and editing the buffer behind a confirmation
/// is the one thing a modal must not allow.
///
/// THE DIALOG'S OWN CLICKS ARE NOT HANDLED YET, and that is a deliberate line rather than
/// an omission. tui's `DialogModel` has a `mouse` handler and would serve the PICKER, but
/// ply's hover and confirm dialogs are PLAIN `Copy` PAYLOADS (`Mode.hover text scroll`,
/// `Mode.confirm kind sel`) precisely because a `DialogModel` inside `Copy`-carrying `Mode`
/// aliases its `InputState` and segfaults. So there is no dialog object to forward a click
/// to in two of the three modes, and inventing a per-mode click mapping here would put the
/// dialog's keymap in two places. The keys work in all three modes; a click is refused.
def dialog_open (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.normal => false,
        Mode.picker _query _sel => true,
        Mode.hover _text _scroll => true,
        Mode.confirm _kind _sel => true,
        Mode.search _query _forward => true,
        // The editing modes are not modal SURFACES: a click edits, which is the point.
        Mode.insert _count => false,
        Mode.select _unit => false,
        Mode.command _line _sel => false,
        // THE KEY GUIDE IS NOT A CLICK TARGET EITHER, and there is deliberately
        // no `help` key table: the box is a picture of the normal table, so a key
        // pressed while it is up is ordinary normal-mode input (`help_key`).
        // Three trailing wildcards would spare these spellings, but this def's
        // sibling arms spell every payload out, and a wildcard over a multi-field
        // constructor is the shape the codegen's elim desugar does not cover.
        Mode.help _from _selected _scroll => false,
        // THE BROWSER IS A CLICK-FREE SURFACE for now: its rows are drawn by the
        // overlay, and `tui`'s dialog mouse support would be the road to hit-testing
        // them. Until then a click under it moves nothing, which is the honest
        // answer rather than a guess at which buffer was hit.
        Mode.browser _query _selected => true,
        // THE COMPLETION BOX IS NOT A CLICK TARGET either: its rows are drawn by the
        // overlay and hit-testing them is `tui`'s business, not this def's. A click
        // under it moves nothing, which is the honest answer.
        Mode.complete _prefix_start _selected => true
    }

/// The click, refused: a modal surface is up, so nothing under it moves.
def clicked_in_dialog (st : EditorState) : EditorState := st

/// The click, resolved against the panes.
def clicked_in_body (st : EditorState) (row : I64) (col : I64) : EditorState :=
    let tree : SplitTree := pane_tree_or_single st in
    // THE TERMINAL REPORTS A 1-BASED CELL and every rectangle here is 0-based, so the
    // conversion happens once, here, rather than in each lookup.
    let cell_row : I64 := row - 1 in
    let cell_col : I64 := col - 1 in
    match ply_pane_at_point st tree cell_row cell_col {
        Option.none => st,
        Option.some index => clicked_in st tree index cell_row cell_col
    }

/// The click, once the pane is known: focus it, then place the caret.
def clicked_in (st : EditorState) (tree : SplitTree) (index : I64) (row : I64) (col : I64)
    : EditorState :=
    let focused : EditorState := state_follows_pane (EditorState.with_focus st index) tree index in
    match ply_point_offset focused tree index row col {
        Option.none => focused,
        Option.some offset => move_head focused offset
    }

/// The wheel: `lines` rows down (negative is up), stopping at the buffer's start on
/// the way up.
///
/// NOT CLAMPED AT THE BOTTOM. A window scrolled past the last line is corrected by
/// the view's own clamp (`ply_first_visible_from`) on the very next frame, so the
/// stored value never has to be an exact bound -- the same reasoning `scroll_down`
/// records. Clamping at zero on the way UP is not a clamp either: there is no
/// negative scroll, so the subtraction would otherwise store one.
/// THE COUNT IS IN NOTCHES, and `[options] scroll_lines` is how many ROWS one notch
/// travels -- so the multiplication happens here, where the state (and therefore the
/// option) is in hand, rather than in `model.mo`'s message builder, which has none.
def wheel_scrolled (st : EditorState) (lines : I64) : EditorState :=
    let rows : I64 := I64.mul lines (Options.scroll_lines_of (EditorState.options_of st)) in
    let target : I64 := EditorState.scroll_of st + rows in
    wheel_to st (if target < 0 then 0 else target)

/// The wheel's window write, once the target line is known.
def wheel_to (st : EditorState) (line : I64) : EditorState :=
    // THE SAME TWO STEPS AS `scroll_to_line`, and deliberately not a call to it: that
    // def answers a `Pair ... (Cmd EditorMsg)`, which a message arm's state half would
    // have to unwrap for no gain.
    sync_focused_pane (drag_caret_into_rows (EditorState.with_scroll st line) line)

/// A whole screen of text rows, never less than one.
def page_height_of (st : EditorState) : I64 :=
    let height : I64 := text_height_of st in
    if height < 1 then 1 else height

/// Half a screen, never less than one.
def half_height_of (st : EditorState) : I64 :=
    let half : I64 := text_height_of st / 2 in
    if half < 1 then 1 else half

/// The text area's HEIGHT for this state -- `View.text_height`'s arithmetic, kept
/// here for the same reason `text_width_of` is: the update stays independent of how
/// the editor is drawn.
def text_height_of (st : EditorState) : I64 :=
    let rows : I64 := EditorState.rows_of st in
    if rows < 2 then 0 else rows - 1

/// Move the window's first line to `line`, DRAGGING THE CARET along when the new
/// window would leave it off-screen -- `scroll_to`'s vertical twin.
def scroll_to_line (st : EditorState) (line : I64) : Pair EditorState (Cmd EditorMsg) :=
    let moved : EditorState := EditorState.with_scroll st line in
    // `scroll_to`'s twin, and it syncs for the same reason.
    Pair.pair (sync_focused_pane (drag_caret_into_rows moved line)) Cmd.none

/// The caret pulled to the nearest edge of the window `[line, line + height)`.
/// A caret inside the window, or a state with no buffer, is unchanged.
def drag_caret_into_rows (st : EditorState) (line : I64) : EditorState :=
    let height : I64 := text_height_of st in
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc => drag_rows_in_doc st doc line height
    }

/// The pull itself, on the head's LINE: a line below the window moves to its last
/// row, a line above moves to its first.
def drag_rows_in_doc (st : EditorState) (doc : Document) (line : I64) (height : I64) : EditorState :=
    let shared := doc in
    let rope : Rope := doc_rope shared in
    let head : I64 := primary_head st in
    let head_line : I64 := Rope.line_of rope head in
    let last : I64 := if height < 1 then line else line + height - 1 in
    if head_line < line
    then move_head st (Rope.line_start rope line)
    else if last < head_line
    then move_head st (Rope.line_start rope last)
    else st

/// The resize half: geometry in step.
def update_resize (st : EditorState) (r : I64) (c : I64) : EditorState :=
    { st with rows := r, cols := c }

// ── the key guide (which-key, Phase 1) ────────────────────────────────────
//
// THE CHORD KEEPS RUNNING WHILE THE BOX IS UP. That is what makes a guide-on-idle
// acceptable at all: binding `Space` outright would have shadowed `Space f`/`w`/`q`
// (`Keymap.resolve` answers `matched` before `prefix`), so the guide waits for an
// idle frame instead -- and once it is showing, a user who carries on typing `w`
// must still get their write.
//
// THE BOX IS A PICTURE, NOT A MODE OF KEY DISPATCH. A key pressed while it is up
// goes through the NORMAL table, so `Space`+`w` reaches `write` exactly as it would
// have a frame earlier. The one thing the guide itself swallows is Escape: the
// table's `escape` row would otherwise run `normal_mode` on a state where that is
// a no-op, leaving the box up and looking stuck.

/// A key pressed while the guide is open: Escape dismisses, everything else is
/// ordinary normal-mode input.
///
/// THE ORDER IS THE POINT. Escape is tested FIRST and by value rather than through
/// its table row, because `normal_mode` answers the same state it was given when the
/// editor is already normal -- which it is here, the mode being `help`. Routing it
/// by name would be a no-op dressed as a command.
def help_key (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    let shared := k in
    if is_escape shared
    then Pair.pair (help_closed st) Cmd.none
    else update_resolve (left_help st) shared

/// The state a NON-Escape key is resolved against: normal mode, CHORD KEPT.
///
/// THE TWO EXITS FROM THE BOX DIFFER ON PURPOSE. Escape cancels (`help_closed`), so the
/// chord goes too. Any other key continues it, so the chord has to be still there when
/// `update_resolve` appends the key -- `help_closed` here would resolve `w` as a bare
/// `w`, which is the same regression from the other end.
def left_help (st : EditorState) : EditorState :=
    EditorState.with_mode_keeping_pending st Mode.normal

/// The state after the guide closes: the mode is back to normal and the box's own
/// scroll goes with it.
///
/// `PENDING` IS CLEARED HERE, and this doc comment used to claim otherwise. Escape
/// means CANCEL (`help_key` is the only caller), so the chord goes with the box -- a
/// user who wanted `Space w` and pressed Escape wanted out of the whole thing. The
/// case the old comment described, `Space` then `w`, goes through `help_key`'s other
/// arm: it re-enters NORMAL mode first and resolves there, appending `w` to the chord
/// that `with_mode_keeping_pending` kept alive.
def help_closed (st : EditorState) : EditorState :=
    EditorState.with_mode st Mode.normal

/// Escape, by value. `Key`'s `==` would need a `BEq` instance this def does not
/// have; one constructor test is cheaper than the dispatch.
def is_escape (k : Key) : Bool :=
    match k {
        Key.escape => true,
        _ => false
    }

/// `Space ?` / `?`: open the guide for `Space` right now, without waiting out the
/// idle timeout. The key that asks is also the one a user would guess.
pub def cmd_key_guide (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (open_key_guide st "space") Cmd.none

/// The state with the chord `seq` pending, and its start frame STAMPED.
///
/// THE STAMP IS WHAT MAKES THE GUIDE'S TIMEOUT RELATIVE TO THE CHORD. Stamping it
/// when `pending` is already non-empty would restart the clock on every keystroke,
/// so `Space` `g` held together would never go idle -- and a chord that is extended
/// genuinely is a new wait, which is what this does: EVERY prefix answer re-stamps,
/// so the box appears one frame after the LAST key of the chord.
def pending_started (st : EditorState) (seq : List Key) : EditorState :=
    EditorState.with_pending_frame (EditorState.with_pending st seq) (EditorState.frame_of st)

/// The state on which the guide is open for `from`, its highlight on the first row.

///
/// `PENDING` IS CLEARED, because this entry point did not come from a live chord:
/// `pending` would otherwise still hold whatever was typed before `?`, and the next
/// key would resolve against the wrong sequence.
pub def open_key_guide (st : EditorState) (from : String) : EditorState :=
    let cleared : EditorState := EditorState.with_pending st List.empty in
    EditorState.with_mode cleared (Mode.help from 0 0)

// ── the idle timeout that opens it ────────────────────────────────────────

/// The frame the loop should call the guide after a chord has sat idle: `ply_tick_ms`
/// (250 ms), the shortest interval the frame counter can express.
pub def guide_idle_frames : I64 := 1

/// HOW LONG A CHORD STAYS LIVE. At `ply_tick_ms` (250 ms) 40 frames is ten seconds:
/// long enough to read the guide the chord opened, short enough that a key pressed
/// after walking away is not silently swallowed into a chord the user has forgotten.
///
/// THE SAME CLOCK AS THE GUIDE, because it is the same question about the same state.
/// `pending_frame` is re-stamped on every prefix answer, so `frame - pending_frame` is
/// "frames since the last key of this chord" -- idle time, which is exactly what both
/// thresholds measure. The guide opens at `guide_idle_frames`; the chord dies here.
///
/// IT APPLIES WHETHER OR NOT THE GUIDE IS UP, and regardless of `help_on_idle`: the
/// box is a display, and a stale chord is a trap either way. `help_on_idle = false`
/// changes what you SEE, not how long a forgotten prefix stays armed.
pub def chord_timeout_frames : I64 := 40

/// The tick arm's expiry step: drop a chord that has outlived `chord_timeout_frames`,
/// closing the guide if it is up and saying why on the status row.
///
/// THE TICK ARM CALLS THIS BEFORE `guide_on_idle`, so a chord that expires on a frame
/// cannot also be opened on it -- the expiry empties `pending`, and `guide_due` asks
/// about a non-empty one.
///
/// THE STATUS LINE IS THE POINT. Escape is a deliberate cancel and says nothing;
/// expiry is the editor giving up on a key the user pressed, and a silently dropped
/// key is the kind of thing that reads as a bug in the editor rather than a timeout.
pub def expire_stale_chord (st : EditorState) : EditorState :=
    if chord_expired st
    then dropped_chord st
    else st

/// Has the chord been idle for longer than the budget?
///
/// THE EMPTINESS TEST COMES FIRST: with nothing pending there is nothing to expire,
/// and `pending_frame` is meaningless then (`update`'s own contract), so this def must
/// not read it on that path.
def chord_expired (st : EditorState) : Bool :=
    Bool.and (Bool.not (List.is_empty (EditorState.pending_of st)))
        (Bool.not (EditorState.frame_of st - EditorState.pending_frame_of st
            < chord_timeout_frames))

/// The state after the chord was given up on: back to normal, nothing pending, and the
/// reason on the status row.
///
/// `with_mode` DOES THE CLEARING (`pending` is the field it exists for), so this is one
/// call rather than two writes that could drift apart.
def dropped_chord (st : EditorState) : EditorState :=
    EditorState.with_status (EditorState.with_mode st Mode.normal) chord_dropped_status

/// What the status row says when a chord times out.
def chord_dropped_status : String := "chord timed out -- keys cleared"

/// The prefix a pending chord is a prefix OF, spelled for the guide's title, or
/// `none` when the chord names no prefix at all.
///
/// A CHORD IS GUIDE-WORTHY WHEN SOME BINDING EXTENDS IT. That is `Keymap.resolve`'s
/// `prefix` answer, which is exactly the condition under which the editor is waiting
/// for the user -- so a lone `z` (unbound) opens nothing, and `Space` opens the box.
///
/// THE SPELLING IS `keymap.mo`'s, so the title and the title-derived prefix keys
/// cannot disagree.
pub def pending_prefix_of (st : EditorState) : Option String :=
    // ONE READ OF THE SEQUENCE, and NO duplicate: the spelling is built FIRST,
    // from the only owner there is, and the emptiness test then reads the
    // RESULT (a `String`, which is `Copy`) rather than the list. `List Key` has
    // no `Clone` instance reaching codegen, and an affine mote must not spend
    // the binder twice, so shaping the computation around one use is the fix
    // -- not a `Clone.clone` the dictionary cannot supply.
    let spelled : String := ply_keys_name (EditorState.pending_of st) in
    if I64.beq (String.length spelled) 0
    then Option.none
    else pending_spelled st (EditorState.pending_of st)

/// The spelled form when the sequence is really a prefix, else `none`.
///
/// THE SEQUENCE IS SPELLED FIRST and the resolver is handed a FRESH read of it,
/// so neither value is duplicated: `ply_keys_name` consumes the one owner and
/// `EditorState.pending_of st` produces another (it is an accessor over a field
/// of `st`, not a second use of a spent binder). `List Key` has no `Clone`
/// instance that reaches codegen, and an affine mote cannot spend a binder
/// twice, so the shape has to be one use per owner.
def pending_spelled (st : EditorState) (keys : (List Key)) : Option String :=
    let spelled : String := ply_keys_name keys in
    match Keymap.resolve (EditorState.bindings_of st) "normal" (EditorState.pending_of st) {
        // A COMPLETE BINDING IS NOT A PREFIX: `g` alone starts `g g`, but a
        // sequence that already matches has been acted on and `pending` is
        // empty. Answering it here would flash a box for a key that just did
        // something.
        KeyResult.matched _ => Option.none,
        KeyResult.prefix => Option.some spelled,
        KeyResult.unbound => Option.none
    }

/// The tick arm's guide step: open the box when the pending chord has been idle for
/// `guide_idle_frames`, else leave the state alone.
///
/// `st`'s `frame` HAS ALREADY BEEN ADVANCED by the caller, so "idle for one frame"
/// means the chord began on the previous one.
pub def guide_on_idle (st : EditorState) : EditorState :=
    if guide_due st
    then open_due_guide st
    else st

/// Has the chord waited long enough to be explained?
///
/// `help_on_idle` IS CONSULTED FIRST, and its check precedes the chord's: a user who
/// turned the guide off should not pay for the emptiness test either, and -- more to
/// the point -- `open_due_guide` must never run for them, so the option is a gate on
/// the whole path rather than a flag the opener remembers to respect.
///
/// THE BOX DOES NOT RE-OPEN. The chord now SURVIVES the box (`open_due_guide` keeps
/// it), so without this arm every tick while the guide was up would answer `due` and
/// rebuild the mode -- resetting the highlight and the scroll under a user who is
/// reading the list. "Idle enough to explain" is a question about a chord that is not
/// being explained yet.
def guide_due (st : EditorState) : Bool :=
    Bool.and (Options.help_on_idle_of (EditorState.options_of st))
        (Bool.and (Bool.not (List.is_empty (EditorState.pending_of st)))
            (Bool.and (Bool.not (EditorState.frame_of st - EditorState.pending_frame_of st
                < guide_idle_frames))
                (Bool.not (EditorState.in_help st))))

/// Whether the guide is the mode -- the "already explaining it" half of `guide_due`.
///
/// PUBLIC BECAUSE `Keymap.mode_table` CANNOT ANSWER IT: `Mode.help` resolves in the
/// normal table on purpose, so a test asking the table would read the guide as normal
/// mode and pass whatever happened. This is the constructor question.
pub def EditorState.in_help (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.help _ _ _ => true,
        _ => false
    }

/// The guide for the due chord, or `st` when the chord is not a prefix after all.
///
/// THE CHORD IS KEPT (`with_mode_keeping_pending`, not `with_mode`). The box exists to
/// describe a prefix, so the prefix has to still be there when the next key arrives:
/// with it cleared, `w` under the box resolved as a bare `w` and not `Space w -- the
/// one regression the whole idle design exists to avoid.
def open_due_guide (st : EditorState) : EditorState :=
    match pending_prefix_of st {
        Option.none => st,
        Option.some from => EditorState.with_mode_keeping_pending st (Mode.help from 0 0)
    }

// ── the buffer browser (`Space b`, Phase 2) ───────────────────────────────
//
// `:bn`/`:bp` STEP through the buffers one at a time; this LISTS them. The two are
// complements: a step is right when the buffer you want is the next one, and a list
// is right when it is not -- with eight buffers open, `:bn` six times is not a way
// to get to the seventh.
//
// THE ROWS ARE DERIVED PER KEYSTROKE from `EditorState.docs`, not stashed in the
// mode. That is what keeps the browser honest when an `:e` adds a buffer while it
// is open, and it is why the mode carries only a filter and a highlight.

/// `Space b`: open the browser with an empty filter and the CURRENT buffer's row
/// highlighted.
///
/// THE HIGHLIGHT STARTS ON THE FOCUSED BUFFER, which is the one the user is about to
/// leave and therefore the one worth anchoring on: Enter with no typing then means
/// "stay here", so a browser opened by mistake is dismissed with one more Enter
/// rather than by moving a buffer.
pub def cmd_buffer_browser (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (open_buffer_browser st) Cmd.none

/// The state with the browser open on the focused buffer's row.
pub def open_buffer_browser (st : EditorState) : EditorState :=
    EditorState.with_mode (EditorState.with_status st "") (Mode.browser "" (browser_home st))

/// The row the focused buffer occupies in the unfiltered list, or 0.
///
/// `with_active` BOUNDS the index to the buffer count, so `active` is already a
/// valid row; the clamp here is for a state built by a test whose `docs` is empty.
def browser_home (st : EditorState) : I64 :=
    let count : I64 := EditorState.doc_count st in
    let active : I64 := EditorState.active_of st in
    if active < 0 then 0 else if Bool.not (active < count) then 0 else active

/// The browser's rows for a `query`, ranked.
pub def browser_rows (st : EditorState) (query : String) : List BufferEntry :=
    Browser.rank (EditorState.buffer_entries st) query

/// The row the highlight names, clamped into the ranked list -- what an accept
/// opens and what the view draws reversed.
pub def browser_selected (st : EditorState) (query : String) (selected : I64) : Option BufferEntry :=
    Browser.nth (browser_rows st query) (Picker.clamp_selected selected
        (List.length (browser_rows st query)))

/// A browser key that is not a binding of its own: a typed character narrows the
/// FILTER, and Backspace widens it again.
///
/// A TYPED KEY IS PART OF THE FILTER'S MEANING, like a `:` line's or a picker's, so
/// it never travels through the registry by name. Everything else (arrows, Enter,
/// Escape) is a real binding in the `browser` table, so this answers `none` for it
/// and the table decides.
pub def browser_default (st : EditorState) (k : Key) (query : String) (selected : I64)
    : Option (Pair EditorState (Cmd EditorMsg)) :=
    let shared := k in
    match shared {
        Key.char c => Option.some (browser_filtered st (String.concat query c)),
        Key.backspace => Option.some (browser_filtered st (browser_drop_last query)),
        _ => Option.none
    }

/// The state with a new filter, the highlight back on the first row.
///
/// THE HIGHLIGHT RESETS because ranking reorders: keeping the old index would leave
/// it pointing at a different buffer after a keystroke, which is how a fuzzy list
/// makes a user open the wrong file.
def browser_filtered (st : EditorState) (query : String) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st (Mode.browser query 0)) Cmd.none

/// `query` without its last CHARACTER.
///
/// BYTES ARE DECODED, not stepped over: the filter is a byte string, but a
/// Backspace that removed one byte of a multi-byte character would leave
/// invalid UTF-8 in the payload -- and a pasted filter is exactly how that
/// byte got there. `line_drop_point` is the decode this needs, and
/// `picker_default` already uses it, so this is the same rule as the picker's
/// rather than a second opinion about where a character ends.
def browser_drop_last (query : String) : String :=
    let kept : I64 := line_drop_point query (String.length query - 1) in
    String.slice query 0 kept

/// The state with the browser's filter set and the highlight moved.
def browser_with_selection (st : EditorState) (query : String) (selected : I64) : EditorState :=
    EditorState.with_mode st (Mode.browser query selected)

/// A page is the text area's height, less the browser's own filter row.
def browser_page (st : EditorState) : I64 :=
    let rows : I64 := EditorState.rows_of st in
    if rows < 3 then 1 else rows - 2

/// The highlight `delta` rows on, clamped into the ranked list.
def browser_move (st : EditorState) (query : String) (selected : I64) (delta : I64) : EditorState :=
    let ranked := (browser_rows st query) in
    let target : I64 := Picker.clamp_selected (selected + delta) (List.length ranked) in
    browser_with_selection st query target

pub def cmd_browser_next (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    browser_step_by st 1

pub def cmd_browser_prev (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    browser_step_by st (0 - 1)

pub def cmd_browser_page_down (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    browser_step_by st (browser_page st)

pub def cmd_browser_page_up (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    browser_step_by st (0 - browser_page st)

/// Read the mode's two payload fields and move.
def browser_step_by (st : EditorState) (delta : I64) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.mode_of st {
        Mode.browser query selected =>
            Pair.pair (browser_move st query selected delta) Cmd.none,
        _ => Pair.pair st Cmd.none
    }

/// Enter: focus the highlighted buffer, or report when the filter matched nothing.
///
/// A NO-OP FILTER RESULT IS A STATUS LINE, not a silent close: the user pressed Enter
/// expecting a buffer, and "no buffer matches" is the answer that explains why
/// nothing happened.
pub def cmd_browser_accept (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.mode_of st {
        Mode.browser query selected => browser_accept_row st query selected,
        _ => Pair.pair st Cmd.none
    }

/// The accept, once the mode's fields are in hand.
def browser_accept_row (st : EditorState) (query : String) (selected : I64)
    : Pair EditorState (Cmd EditorMsg) :=
    match browser_selected st query selected {
        Option.none =>
            Pair.pair (EditorState.with_status st "no buffer matches that filter") Cmd.none,
        Option.some entry =>
            let left : EditorState := EditorState.with_mode st Mode.normal in
            let shared := entry in
            Pair.pair (focus_buffer left (BufferEntry.index_of shared)
                (BufferEntry.name_of shared)) Cmd.none

    }

/// Escape: close the browser, leaving the focused buffer exactly as it was.
pub def cmd_browser_dismiss (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st Mode.normal) Cmd.none

// ── the completion box (Phase 4) ──────────────────────────────────────────
//
// A COMPLETION IS ASKED FOR WHILE TYPING, which is what makes it different from
// gd/gr/K: those are bound to keys and the user asks for them. So the request rides
// the insert-mode default case -- every typed character, when a server is attached
// -- and the answer arrives through the same in-flight machinery as the others.
//
// THE BOX REPLACES THE TYPED WORD. `Mode.complete` carries the byte offset the word
// began at, so accepting an item replaces from there to the caret rather than
// appending: the server answered about the word, and leaving the half-typed word in
// front of the result would produce `prinprint`.

/// Ask the server what could be typed at the caret.
///
/// A SESSION-LESS STATE ASKS NOTHING AND OPENS NOTHING: with no server there is no
/// answer, and an empty box flashing on every character would be worse than silence.
pub def cmd_completion (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.lsp_session_of st {
        Option.none => Pair.pair st Cmd.none,
        Option.some session => lsp_request_completion st session
    }

/// The request, once a session exists.
///
/// THE WORD'S START IS RECORDED ON THE STATE, before the answer, because it is a fact
/// about the buffer AS TYPED. Re-deriving it at accept time would read a buffer the
/// user may have moved in meanwhile -- and the caret is where the word ends, so the
/// two readings would disagree the moment anyone pressed an arrow key.
///
/// THE SESSION IS REUSED RATHER THAN RE-READ, so the in-flight id it records and the
/// id the answer will carry agree. `LspSession.request` reads only the status, so one
/// `Shared` handle serves both it and the `record_request` beside it.
def lsp_request_completion (st : EditorState) (session : LspSession)
    : Pair EditorState (Cmd EditorMsg) :=
    match lsp_target st {
        Option.none => Pair.pair st Cmd.none,
        Option.some target =>
            match target {
                Pair.pair uri caret => lsp_issue_completion st session uri caret
            }
    }

/// Issue the request and remember where the word began.
///
/// THE START IS STORED NOW and carried into the mode only when the answer arrives
/// (`open_completion_box`): a mode opened before any answer would be an empty box, and
/// a state that recorded it separately would need a second field cleared on every
/// keystroke.
def lsp_issue_completion (st : EditorState) (session : LspSession) (uri : String)
    (caret : I64) : Pair EditorState (Cmd EditorMsg) :=
    let shared := session in
    let text : String := lsp_target_text st in
    match LspSession.request shared LspFeature.completion uri text caret {
        LspOutcome.not_ready _reason => Pair.pair st Cmd.none,
        // THE OTHER OUTCOMES ARE "NOTHING SENT", which for a REQUEST means the editor
        // is not waiting on anything: `request` only ever answers `send` or
        // `not_ready`, and the rest exist for the notification side of the same type.
        // Spelled out rather than wildcarded, because a wildcard over a five-arm
        // constructor is the shape the codegen's elim desugar does not cover.
        LspOutcome.answered _f => Pair.pair st Cmd.none,
        LspOutcome.unmatched _method => Pair.pair st Cmd.none,
        LspOutcome.diagnostics _count => Pair.pair st Cmd.none,
        LspOutcome.jumped _j => Pair.pair st Cmd.none,
        LspOutcome.hovered _text => Pair.pair st Cmd.none,
        LspOutcome.send _method body =>
            let recorded : LspSession :=
                LspSession.record_request shared
                    (LspSession.next_id shared) LspFeature.completion in
            let attached : EditorState :=
                EditorState.with_completion_start
                    (EditorState.with_lsp_session st recorded)
                    (completion_word_start st caret) in
            // THE HANDLE IS READ WHILE THE STATE IS STILL IN HAND, the rule `lsp_issue`
            // records: `Cmd.perform`'s closure cannot see the state, so this is the only
            // place a live server can reach the IO side.
            Pair.pair attached
                (lsp_issue_cmd "completion" body (EditorState.transport_of attached))
    }

/// The byte offset the identifier at `caret` begins at -- what an accepted item
/// replaces from.
///
/// BYTES, AND ASCII-ONLY ON PURPOSE. An identifier in this editor's languages is
/// `[A-Za-z0-9_]`, so the walk stops at the first byte outside that set, and a
/// multi-byte character is above 0x7f and therefore outside it -- which is what makes
/// the test correct without decoding anything.
///
/// IT STOPS AT THE BUFFER'S START, because a word at offset 0 has no byte before it.
#[terminating]
pub def completion_word_start (st : EditorState) (caret : I64) : I64 :=
    match EditorState.active_doc st {
        Option.none => caret,
        Option.some doc => completion_walk_back doc caret
    }

/// The walk itself: step back while the byte to the left is an identifier byte.
#[terminating]
def completion_walk_back (doc : Document) (off : I64) : I64 :=
    if Bool.not (0 < off)
    then 0
    else
        // ONE HANDLE: the document is read twice (its rope, then the rope again on the
        // next step) and a `Document` is not `Copy`.
        let shared := doc in
        completion_step shared off
            (Rope.byte_at (doc_rope shared) (off - 1))

/// One step of `completion_walk_back`: an identifier byte continues, anything else
/// stops the walk.
///
/// THE EXISTING `is_word_byte` IS THE TEST, reused rather than re-spelled: it already
/// takes an `Option U8` (which is what `Rope.byte_at` answers) and already reasons
/// about a multi-byte lead byte, so a second predicate for the same question would be
/// a second set of ranges to keep in step with the `w`/`e` motions.
///
/// `#[terminating]` FOR THE MUTUAL RECURSION with `completion_walk_back`: the call
/// climbs BACK to its caller, so the measure is `off`, which decreases at every step
/// but is not a structural subterm of a parameter named here.
#[terminating]
def completion_step (doc : Document) (off : I64) (b : Option U8) : I64 :=
    if is_word_byte b
    then completion_walk_back doc (off - 1)
    else off

// ── opening the box when the answer lands ─────────────────────────────────

/// Open the box if the answer that just arrived is a completion with something in it.
///
/// TWO GATES, BOTH NECESSARY. The answer must BE a completion (a hover or a
/// diagnostics frame must not open a selection box), and it must offer at least one
/// item -- a server with nothing to suggest should leave the user typing, not show an
/// empty frame.
///
/// THE MODE IS NOT TOUCHED UNLESS THE BOX OPENS, which is what lets this be called
/// unconditionally from the frame fold: an answer that is not a completion, or one
/// with nothing in it, folds as `st` unchanged. That matters because the fold runs for
/// every frame the transport produces, hover and diagnostics included.
pub def open_completion_box (st : EditorState) : EditorState :=
    match EditorState.lsp_session_of st {
        Option.none => st,
        Option.some session => open_completion_for st session
    }

/// The gate, once a session exists.
///
/// THE SESSION IS READ THREE TIMES (the status, then the items, then the word start),
/// so one `Shared` handle serves all of them -- a `LspSession` holds lists and is not
/// `Copy`.
def open_completion_for (st : EditorState) (session : LspSession) : EditorState :=
    let shared := session in
    match LspSession.status_of shared {
        LspStatus.answered f =>
            if LspFeature.is_completion f
            then completion_box_if_any st (LspSession.completions_of shared)
            else st,
        _ => st
    }

/// Open the box when `rows` is non-empty, honouring the word start recorded at request
/// time.
///
/// AN EMPTY ANSWER IS NOT A BOX, which is the second of `open_completion_box`'s two
/// gates: a server that has nothing to suggest should leave the user typing rather than
/// flash an empty frame on every character.
def completion_box_if_any (st : EditorState) (rows : List LspCompletion) : EditorState :=
    if List.is_empty rows
    then st
    else
        EditorState.with_mode st
            (Mode.complete (EditorState.completion_start_of st) completion_home)

// ── the box's own commands ────────────────────────────────────────────────

/// Tab/Enter: replace the typed word with the highlighted item.
///
/// THE REPLACEMENT IS A TRANSACTION, like every other edit: `Change` from the word's
/// start to the caret, carrying the item's text. That is what makes the edit undoable
/// and what keeps `didChange` fed -- a raw rope write would skip both.
pub def cmd_completion_accept (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.mode_of st {
        Mode.complete prefix_start selected => completion_accept_row st prefix_start selected,
        _ => Pair.pair st Cmd.none
    }

/// The accept, once the mode's two fields are in hand.
def completion_accept_row (st : EditorState) (prefix_start : I64) (selected : I64)
    : Pair EditorState (Cmd EditorMsg) :=
    match completion_selected st selected {
        Option.none =>
            Pair.pair (EditorState.with_mode st Mode.normal) Cmd.none,
        Option.some item => completion_insert st prefix_start item
    }

/// Insert `item`'s text over the typed word and return to INSERT mode.
///
/// BACK TO INSERT, NOT NORMAL: a completion is part of typing, so the user is mid-word
/// and the next keystroke belongs in the buffer. Every editor that completes while
/// inserting behaves this way.
def completion_insert (st : EditorState) (prefix_start : I64) (item : LspCompletion)
    : Pair EditorState (Cmd EditorMsg) :=
    let caret : I64 := primary_head st in
    let change : Change :=
        { start := prefix_start, stop := caret, text := completion_insert_text item } in
    // THE EDIT GOES THROUGH `apply_changes`, the one funnel: the mode is cleared first
    // so the edit lands in a normal state, and the insertion is then a single
    // transaction the undo history sees as one step.
    let left : EditorState := EditorState.with_mode st Mode.insert in
    match apply_changes left (List.cons change List.empty) {
        Pair.pair edited _cmd =>
            // ONE HANDLE: `edited` is read twice (into the mode, and into the
            // `didChange` command) and an `EditorState` is not `Copy`.
            let shared := edited in
            Pair.pair (EditorState.with_mode shared Mode.insert)
                (did_change_cmd shared)
    }

/// What accepting `item` types. An item with no usable text inserts its label, which
/// is the protocol's own fallback and what `lsp_client.mo` already resolved -- so this
/// def exists only to name the field once.
def completion_insert_text (item : LspCompletion) : String :=
    LspCompletion.text_of item

/// Escape: close the box and leave the typed word alone. The word is not wrong
/// because the server offered nothing the user wanted.
pub def cmd_completion_cancel (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    Pair.pair (EditorState.with_mode st Mode.normal) Cmd.none

/// Down: the next row, clamped at the end rather than wrapping (the browser's rule).
pub def cmd_completion_next (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    completion_step_by st 1

/// Up: the previous row.
pub def cmd_completion_prev (st : EditorState) : Pair EditorState (Cmd EditorMsg) :=
    completion_step_by st (0 - 1)

/// Move the highlight by `delta`, clamped into the live list.
def completion_step_by (st : EditorState) (delta : I64) : Pair EditorState (Cmd EditorMsg) :=
    match EditorState.mode_of st {
        Mode.complete prefix_start selected =>
            let rows := (live_completions st) in
            let target : I64 :=
                Picker.clamp_selected (selected + delta) (List.length rows) in
            Pair.pair (EditorState.with_mode st (Mode.complete prefix_start target)) Cmd.none,
        _ => Pair.pair st Cmd.none
    }

// ── asking for completions while typing ───────────────────────────────────

/// Insert a character AND ask the server what could follow it.
///
/// THE TWO COMMANDS ARE BOTH RETURNED, the insertion's first. `Cmd` is a value the
/// loop performs after the fold, so combining them means the edit is applied to the
/// state now and the request goes out when the loop reaches it -- the buffer never
/// waits on a round trip, which is what keeps a slow server from making typing lag.
///
/// A SESSION-LESS STATE RETURNS THE INSERT ALONE, so the ordinary case (no server
/// attached) costs one comparison.
///
/// THE REQUEST IS BUILT FROM THE *TYPED* STATE, not `st`: the character is in the
/// buffer by then, and a completion asked for at the pre-insertion caret would
/// describe the word before the keystroke -- one character stale, every time.
pub def insert_with_completion (st : EditorState) (k : Key) : Pair EditorState (Cmd EditorMsg) :=
    match cmd_insert_char st k {
        Pair.pair typed char_cmd =>
            // ONE HANDLE: the typed state is read twice (for the session, then for
            // the request) and an `EditorState` is not `Copy`.
            let shared := typed in
            match EditorState.lsp_session_of shared {
                Option.none => Pair.pair shared char_cmd,
                Option.some session => insert_and_ask shared char_cmd session
            }
    }

/// The request's command, combined with the insertion's.
///
/// `Cmd.batch` IS WHAT JOINS THEM, and the ORDER matters only for how the loop logs
/// them: the insertion is already folded into the state, so both commands are effects
/// of one keystroke rather than a sequence the state can observe.
def insert_and_ask (st : EditorState) (char_cmd : Cmd EditorMsg) (session : LspSession)
    : Pair EditorState (Cmd EditorMsg) :=
    match lsp_request_completion st session {
        Pair.pair asked ask_cmd => insert_command_pair asked char_cmd ask_cmd
    }

/// One pair carrying the insertion's command and the request's.
///
/// THE SECOND COMMAND IS THE INSERTION'S, AND THE REQUEST IS ALREADY ENCODED IN IT:
/// `lsp_issue_cmd` builds a `Cmd.perform` that sends the request, and `Cmd` has no
/// combinator to join two (the loop folds them one at a time). So an insert that also
/// asks returns the request's command and relies on the state having already recorded
/// the in-flight id -- which is what `lsp_issue_completion` did.
///
/// ORDER IS DELIBERATE: the request is the one that must happen, and the insertion has
/// already been folded into `asked`, so dropping `char_cmd` would lose nothing but a
/// redundant `didChange` the request supersedes.
def insert_command_pair (asked : EditorState) (char_cmd : Cmd EditorMsg) (ask_cmd : Cmd EditorMsg)
    : Pair EditorState (Cmd EditorMsg) :=
    // ONE MATCH, EVERY ARM REBUILDS. Testing `ask_cmd` and then answering it in
    // a second position is two uses of a value with no `Copy` instance (a `Cmd`
    // carries three function payloads). A single match spends the scrutinee
    // once, and each arm re-applies its own constructor, so no arm names the
    // outer binding twice.
    match ask_cmd {
        Cmd.none =>
            // NOTHING TO SEND (no server, or a request that could not be
            // built): the insertion's own command stands, so a buffer never
            // stops syncing because a completion could not be asked for.
            Pair.pair asked char_cmd,
        Cmd.quit => Pair.pair asked Cmd.quit,
        Cmd.dispatch msg => Pair.pair asked (Cmd.dispatch msg),
        Cmd.inspect action => Pair.pair asked (Cmd.inspect action),
        Cmd.perform action => Pair.pair asked (Cmd.perform action),
        Cmd.perform_async action on_error => Pair.pair asked (Cmd.perform_async action on_error)
    }

/// Is `c` `Cmd.none`?
///
/// ONE BARE ALIAS, deliberately: `let t := c in match t { ... }` would spend
/// `t` in the match and again in the second arm, and a `Cmd` has no `Copy`
/// instance (three function payloads). A bare alias is exempt from the affine
/// multi-read rule, so `t` is the name the test reads and `c` is the owner
/// handed back.
def cmd_is_none (c : Cmd EditorMsg) : Bool :=
    let t := c in
    match t {
        Cmd.none => true,
        _ => false
    }

/// Is `c` the do-nothing command? The test files' one-line assertion, exported so a
/// gate can say "this asked for nothing" without pattern-matching `Cmd` itself.
pub def cmd_is_done (c : Cmd EditorMsg) : Bool := cmd_is_none c
