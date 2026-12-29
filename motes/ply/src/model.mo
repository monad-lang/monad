// Ply's document and, later, the editor model.
//
// Phase 1 needs `Document` -- the thing a transaction transforms -- and
// nothing else from the plan's §3 block. `EditorState`/`EditorMsg`/`Command`
// arrive with the keymap (Phase 2) and pull in `tui`'s types, so they stay
// out until then: a Phase 1 mote that does not import `tui` keeps its pure
// core checkable without the widget tree's scope.
//
// `Document.version` BUMPS EXACTLY ONCE PER APPLIED TRANSACTION (the plan's
// §3 note, and the Phase 1 gate's last case). It is the number LSP
// `didChange` (Phase 6) checks, so the bump lives in `transaction.mo`'s
// apply, not in any caller -- a caller that could forget it is a caller
// that would.

use init::copy {Copy}
use init::shared {Shared}
use std::process {Child}
use std::list {List.contains_by}
use lib::types {Rope, Selections, History, Mode, SplitTree}
use lib::lsp_client {LspDiagnostic, LspSession, LspJump}
use lib::rope {Rope.of_string, Rope.to_string}
use lib::history {History.empty, History.commit, History.mark_saved, History.with_max_revisions}
use lib::selection {Selections.cursor}
use lib::keymap {Binding, Keymap.default_bindings}
use lib::config {Options, LspCommand}
use lib::languages {Languages, LanguageSpec, Languages.empty, Languages.spec_for}

use tui::types {Key, Event, MouseEvent, MouseButton}
use tui::tui {Cmd}

/// One open buffer: its text as a rope, its undo tree, and the version a
/// transaction bumps.
///
/// IT DOES NOT HOLD SELECTIONS. A selection belongs to a VIEW: one buffer can be
/// shown by several panes at once, each with its own caret, so a caret stored on
/// the buffer would be shared by every one of them. Selections live on
/// `EditorState` instead -- one per open buffer, carried across a buffer switch
/// -- which is Phase 8's Step A, the thing `:vsp` needed before it could exist.
///
/// `History` still records a selection per revision: that is the UNDO record,
/// where a caret legitimately outlives the keystroke that changed it.
pub struct Document {
    /// The file it came from, or `none` for a scratch buffer. A path is
    /// data, not an open handle (Phase 4 reads and writes through `IO`,
    /// on open and on save).
    path : Option String,
    /// The whole text. Persistent: every revision points at a rope it
    /// shares with the revisions around it.
    rope : Rope,
    /// The undo tree. `History.current` names the revision `rope` IS --
    /// a document is a history position plus its text.
    history : History,
    /// The edit language, for the highlighter's table (Phase 3) and the
    /// LSP client's languageId (Phase 6). `"text"` is the no-highlight
    /// default.
    language : String,
    /// Bumped once per applied transaction by `transaction.mo`, never by
    /// a caller, never by undo/redo (those move `History.current`, and the
    /// buffer's on-disk identity did not change).
    version : I64,
    /// The diagnostics the server last published FOR THIS DOCUMENT, already
    /// placed on its byte offsets (Phase 6's `publishDiagnostics`).
    ///
    /// PLACED ONCE, AT THE FOLD -- NOT PER FRAME, AND NOT AT RENDER TIME.
    /// A wire diagnostic carries a 0-based `line`/`character` pair, and turning
    /// that into a byte offset needs a `LineIndex` over the document's WHOLE
    /// text (`LspSession.diagnostics_against` builds one with `Rope.to_string`,
    /// which is O(n)). Paying that once per arriving frame is right; paying it
    /// once per repaint would be O(n) per keystroke on a 10k-line buffer. So the
    /// fold computes and stores, and `view.mo` only paints.
    ///
    /// IT LIVES ON THE DOCUMENT RATHER THAN THE SESSION, which is where it was
    /// first put. The session is one per editor while documents are many, and a
    /// placed offset is only meaningful against the text it was placed in: a
    /// session-held list would paint one file's squiggles over another's bytes
    /// after `:e`, and they would survive an edit that moved the text under
    /// them. A document's own list is emptied by the edit path (`transaction.mo`
    /// rebuilds this record without it), which is the honest behaviour -- a
    /// stale offset is worse than no underline.
    ///
    /// `List.empty` is the ordinary state: no server attached, or one that has
    /// published nothing for this buffer.
    diagnostics : List LspDiagnostic
}

/// A document over `text` with a bare cursor at 0: the state Phase 4
/// opens a file into, and the one every test builds.
///
/// THE HISTORY IS SEEDED, NOT EMPTY: the opened text is revision 0, so
/// the first edit commits revision 1 and an undo walks back to the file
/// as it was opened -- not to nothing. A document whose history started
/// empty would have nothing to undo after its first edit, and `:q`'s
/// dirty check would read the wrong baseline.
///
/// THE SEEDED REVISION IS ALSO THE SAVED ONE: the text a document is
/// created over is the baseline it came from (a file's bytes on open, a
/// scratch buffer's empty start), so the dirty flag -- `current !=
/// saved`, Phase 4's `Space w`/`:q` rule -- reads FALSE on every fresh
/// document. Without the mark the seeded revision would read dirty
/// forever, and `:q` would refuse to quit a buffer nobody touched.
///
/// One constructor for every `Document` in the program (the plan's
/// two-host struct-literal risk names why: a struct literal that omits a
/// field checks clean on both hosts and reads garbage at runtime, so the
/// field list lives in exactly one place).
pub def Document.of_text (text : String) : Document :=
    let rope : Rope := Rope.of_string text in
    // THE ROPE IS BUILT ONCE, and the seeded revision 0 shares the tree the
    // document holds (`History.commit` takes the rope, not the text) -- so
    // opening a file pays `Rope.of_string` once, and undo's baseline is the
    // very same persistent structure rather than an equal copy.
    match History.commit History.empty rope (Selections.cursor 0) List.empty 0 {
        Pair.pair seeded _ =>
            { path := Option.none,
                rope := rope,
                history := History.mark_saved seeded,
                language := "text",
                version := 0,
                diagnostics := List.empty }
    }

/// The document with its edit language set: the highlighter's table
/// choice (Phase 3) and the LSP client's `languageId` (Phase 6). Phase
/// 4's open derives it from the file's extension; a test sets it
/// directly, and nothing else does -- the language is open-time data,
/// not a per-keystroke field.
pub def Document.with_language (doc : Document) (lang : String) : Document :=
    { doc with language := lang }

/// The document with its file path set: Phase 4's open, and nothing else
/// (a scratch buffer keeps `Option.none`, and `Space w` refuses it --
/// there is no file to write).
///
/// A PATH IS DATA, NOT A HANDLE: the file was read before this builder
/// ran, and `cmd_write`'s action writes it after, so no descriptor rides
/// in the document.
pub def Document.with_path (doc : Document) (p : String) : Document :=
    { doc with path := Option.some p }

/// The document with its history replaced -- the builder a save uses to
/// move `saved` onto the current revision. The history travels as an
/// ARGUMENT rather than being read from the document here: a `Document`
/// is not `Copy` (its history holds a `BTreeMap`), so a def that both
/// reads a field and updates the record would trip the affine rule at
/// its own binder. `commands.mo`'s `doc_history` is the read.
pub def Document.with_history (doc : Document) (h : History) : Document :=
    { doc with history := h }

/// The document's placed diagnostics, or `List.empty` when the server has
/// published none for it. `view.mo` reads this once per row widget.
pub def Document.diagnostics_of (doc : Document) : List LspDiagnostic :=
    match doc { { diagnostics, .. } => diagnostics }

/// The document with its diagnostics replaced -- what the LSP fold writes once
/// a `publishDiagnostics` frame has arrived and been placed on this document's
/// byte offsets. The list travels as an ARGUMENT rather than being read from
/// the document here, for the same reason `with_history` takes its history: a
/// `Document` is not `Copy`, so a def that read a field and updated the record
/// would use its binder twice.
pub def Document.with_diagnostics (doc : Document) (ds : List LspDiagnostic) : Document :=
    { doc with diagnostics := ds }

/// The document's whole text, for the writer. O(n) over the leaves --
/// the right price at save time and the wrong one per keystroke, so
/// nothing in the editing loop calls it.
pub def Document.text_of (doc : Document) : String :=
    match doc { { rope, .. } => Rope.to_string rope }

/// The document's language, for the LSP `didOpen` notification's
/// `languageId`. Read once, like the other accessors.
pub def Document.language_of (doc : Document) : String :=
    match doc { { language, .. } => language }

/// The document's version, for the LSP `didChange` notification. `transaction.mo`
/// bumps this once per applied edit, which is why it is the honest value to send
/// -- a server keyed on versions must see it move.
pub def Document.version_of (doc : Document) : I64 :=
    match doc { { version, .. } => version }

/// The language name a path's extension names: `monad` for `.mo`, `text` (the
/// no-highlight default) for everything else. Phase 3's `Highlight.config_for`
/// takes the same names, and "text" is its fallback too -- an editor must open
/// any file, not only the ones it can color.
///
/// IT LIVES HERE, not in `main.mo`, because `:e <path>` (`commands.mo`) opens
/// files too: the binary and the command line must derive the same language
/// or the same file would highlight differently depending on how it was
/// opened. `main.mo`'s own tests point at this def.
///
/// Matched case-sensitively: `.MO` is not `.mo` anywhere else in this corpus,
/// and guessing would only make the highlighter's table wrong in a way nothing
/// reports.
///
/// ARGUMENT ORDER: `String.ends_with` takes the STRING first and the suffix
/// second (`std`'s other user, `acorn::passes`, reads `ends_with path ".md"`).
/// That is the opposite of `String.starts_with`, which takes the prefix first
/// -- the pair is an easy one to write backwards, and backwards here is
/// silently always-false.
pub def Document.language_for_path (path : String) : String :=
    if String.ends_with path ".mo" then "monad" else "text"

/// A document opened from a file: its text, its path, and the language its
/// extension names. The ONE open constructor, so `main.mo`'s argv path and
/// Phase 5's `:e <path>` cannot build different documents for one file.
///
/// Built through THREE annotated locals rather than one expression: a
/// struct-update expression in argument position is the two-host inference
/// hazard, and `Document.of_text` is the one constructor for a `Document`'s
/// field list.
pub def Document.of_file (path : String) (text : String) : Document :=
    let base : Document := Document.of_text text in
    let named : Document := Document.with_path base path in
    Document.with_language named (Document.language_for_path path)

/// Whether this document came from `path` -- how `:e` decides between
/// focusing an open buffer and adding a second one.
pub def Document.has_path (doc : Document) (path : String) : Bool :=
    match Document.path_of doc {
        Option.some p => String.beq p path,
        Option.none => false
    }

/// The document's path, or `none` for a scratch buffer.
pub def Document.path_of (doc : Document) : Option String :=
    match doc { { path, .. } => path }

/// The document's history, read once (see `with_history` on why the
/// save's two halves are separate defs).
pub def Document.history_of (doc : Document) : History :=
    match doc { { history, .. } => history }

/// Whether the buffer has unsaved changes: the current revision is not
/// the saved one. The one place the rule is spelled, so the status
/// line's `[+]` and the `Space q` refusal cannot disagree (`view.mo`
/// delegates here).
pub def Document.dirty (doc : Document) : Bool :=
    match doc { { history, .. } => ply_history_dirty history }

/// The history's own dirty bit: `current != saved`.
def ply_history_dirty (h : History) : Bool :=
    match h {
        { current, saved, .. } => Bool.not (I64.beq current saved)
    }

/// The document with the current revision marked saved: what a
/// successful write does, so `Document.dirty` turns off. A SAVE DOES NOT
/// COMMIT A REVISION -- the text did not change, only which revision is
/// on disk -- so `saved` moves and nothing else does.
///
/// The two reads go through a `Shared` handle: a `Document` is not
/// `Copy` (its history holds a `BTreeMap`), so a def that reads a field
/// AND updates the record would use its binder twice.
pub def Document.mark_saved (doc : Document) : Document :=
    let doc2 := doc in
    Document.with_history doc2
        (History.mark_saved (Document.history_of doc2))

/// THE DOCUMENT WITH THE EDITOR'S UNDO BOUND APPLIED -- `config.mo`'s
/// `[options] max_revisions`, stamped onto the history `commands.mo`'s apply path
/// commits into.
///
/// ONE WRITE PER EDIT, and it is a pure field write on a record the editor is about
/// to rebuild anyway: the prune it enables is what bounds the session's memory, and
/// a bound nobody stamps is a bound that never applies (`History.empty` is
/// unbounded).
///
/// THE READ AND THE WRITE GO THROUGH ONE ALIAS for the reason `mark_saved` states:
/// a `Document` is not `Copy`, so a def that reads a field and updates the record
/// would use its binder twice.
pub def Document.with_revision_bound (doc : Document) (n : I64) : Document :=
    let doc2 := doc in
    Document.with_history doc2
        (History.with_max_revisions (Document.history_of doc2) n)

/// Everything a write needs -- the path (`none` for a scratch buffer) and
/// the whole text -- read in ONE match. Two accessors would read the
/// `Document` binder twice, which the affine rule refuses for a
/// non-`Copy` record; one match is one read.
pub def Document.save_target (doc : Document) : Pair (Option String) String :=
    match doc {
        { path, rope, .. } => Pair.pair path (Rope.to_string rope)
    }

// ── The status-line lines the file commands print ────────────────────────
//
// Three fixed strings, each named once so the message a user sees and the
// message a test asserts cannot drift apart. They hang off `EditorState`
// because that is the record whose `status` field carries them.

/// The status while a write is in flight. It is replaced in the same
/// frame by the `save_result` fold, so it is only ever visible on a
/// pathologically slow disk -- but it is the honest thing to say.
pub def EditorState.writing_status : String := "writing..."

/// A write with no path: a scratch buffer has no file to open.
pub def EditorState.no_path_status : String := "no path to write"

/// The `Space q` refusal. It NAMES THE WAY OUT: a bare "no" would leave
/// the user with an unsaved buffer and no idea which key discards it.
pub def EditorState.dirty_quit_status : String := "unsaved changes; Space Q quits without saving"

// ── The editor model (the plan's §3 remainder) ──────────────────────────

/// ONE ATTACHED LANGUAGE SERVER: the process, the languages it serves, and the session
/// that holds its answers.
///
/// `server` IS THE `[language-server.<name>]` KEY, and it is kept rather than derived
/// from `languages` because a status line that says which server answered is more useful
/// than one that says which language asked. `languages` is the set from
/// `Languages.languages_for_server`, so a buffer finds its attachment by its own
/// language name.
pub struct Attachment {
    /// The `[language-server.<name>]` key this attachment was spawned for.
    server : String,
    /// The language names this process serves, from the registry. A buffer whose
    /// language is in here talks to this attachment.
    languages : List String,
    /// The running process, read through `Shared` because a handle is spawned once and
    /// read by every request.
    ///
    /// `Option` BECAUSE A SESSION EXISTS BEFORE A PROCESS DOES: the handshake value can
    /// be built and folded (and is, by every pure test of the session logic and by the
    /// transport's own retry path) while no `Child` exists yet. An `Option` here is what
    /// keeps that state representable rather than forcing a dummy handle, and
    /// `Attachment.transport_of` answers the `Option` a caller already handles.
    transport : Option (Shared Child),
    /// The session: handshake status, negotiated encoding, ids in flight, last answers.
    session : LspSession
}

/// The server's name, read once.
pub def Attachment.server_of (a : Attachment) : String :=
    match a { { server, .. } => server }

/// The languages it serves, read once.
pub def Attachment.languages_of (a : Attachment) : List String :=
    match a { { languages, .. } => languages }

/// The process, read once.
pub def Attachment.transport_of (a : Attachment) : Option (Shared Child) :=
    match a { { transport, .. } => transport }

/// The session, read once.
pub def Attachment.session_of (a : Attachment) : LspSession :=
    match a { { session, .. } => session }

/// An attachment is a name, a list of names, a shared handle and a `Copy` session -- all
/// immutable values -- so a duplicate is field-wise sound. It exists for the same reason
/// `Languages` does: every request reads the transport and the session, and the affine
/// rule would otherwise demand an alias at each site.
pub instance Copy Attachment {
    def copy (a : Attachment) : Pair Attachment Attachment :=
        let one : Attachment :=
            { server := a.server, languages := a.languages, transport := a.transport,
                session := a.session } in
        let two : Attachment :=
            { server := a.server, languages := a.languages, transport := a.transport,
                session := a.session } in
        Pair.pair one two
}
//
// `EditorState` is the Elm model `update` folds. Modes are RUNTIME DATA,
// not an indexed monad (Decision 3): the mode is chosen by the next
// keystroke, which a compile-time index cannot follow, so wrong-mode
// commands are ruled out by the keymap's mode tables and not by types.
//
// The registers field is an ADDITION to the plan's §3 record: `y`/`p`
// (§4's yank/paste) need somewhere to put the text, and the plan's field
// list has no slot. It is the internal-register Known Limitation (the
// plan's own wording: "Clipboard is internal registers only"), so the
// list IS the whole clipboard story for now.

/// The loop's message type: a key, a resize, a tick, or one LSP frame
/// body (Phase 6 -- `lsp_frame` folds as a no-op until the client lands,
/// so the message the wire will send is already in place).
///
/// NO `#[derive BEq]` here: this file holds function bodies, and a
/// derive-bearing file must hold none (`motes/tui/src/types.mo`'s rule).
pub type EditorMsg {
    key (k : Key),
    resize (rows : I64) (cols : I64),
    tick,
    /// One frame's drain of the server finished with nothing to say.
    ///
    /// THE PUMP'S QUIET ANSWER, AND IT EXISTS SO THE TICK ARM CAN PUMP AT ALL.
    /// `motes/tui/src/tui.mo`'s `step_cmd` folds a command's result message
    /// INSIDE the same frame, so a pump that answered `tick` would make the tick
    /// arm issue another pump, forever, within one frame -- a stack overflow,
    /// not a slow frame. That hazard is why the pump sat unwired for a while:
    /// `tick` STARTS a drain, this ENDS one, and the two arms together are what
    /// keep the fold finite. Folded, it changes nothing the user can see.
    lsp_idle,
    lsp_frame (body : String),
    /// A RAW CHUNK of the server's stdout, to be fed to the live session
    /// (`LspSession.feed` splits it into however many frames arrived). Distinct
    /// from `lsp_frame`, which carries ONE already-split body: the reader cannot
    /// know how many frames a chunk holds, and the session is the only thing
    /// that can, so the split belongs where the session lives.
    lsp_chunk (text : String),
    /// A write finished: `ok` says the file was written, `msg` is the
    /// status line's report (the path on success, the OS message on
    /// failure). THE IO CANNOT TOUCH THE STATE -- `Cmd.perform`'s action
    /// sees only `Unit` -- so the result comes back as a message and the
    /// pure `update` folds it in. Phase 6's `lsp_frame` is the same shape
    /// for the same reason.
    save_result (ok : Bool) (msg : String),
    /// Stop the editor. A MESSAGE RATHER THAN A COMMAND, so a decision made
    /// on the IO side can still end the program: `Cmd.perform`'s action
    /// returns a message, and nothing it returns can BE a `Cmd`. `:wq` needs
    /// exactly that -- write, and only quit if the write succeeded -- so the
    /// successful action answers with this and `update` turns it into
    /// `Cmd.quit`.
    quit,
    /// The server was TOLD about a buffer (`textDocument/didOpen` was sent, and
    /// succeeded). Folded by recording the URI in `EditorState.announced`, which
    /// is what makes the announcement happen exactly once per buffer.
    ///
    /// A MESSAGE RATHER THAN A STATE WRITE, because the send is IO and the pure
    /// fold cannot see it: the announcement is issued as a `Cmd.perform`, and its
    /// answer travels back here (the same split as `save_result`).
    did_open (uri : String) (language : String) (text : String),
    /// The left button moving while it is HELD, at a terminal cell. Extends the
    /// selection from `EditorState.drag_anchor`.
    drag (row : I64) (col : I64),
    /// The left button RELEASED. Ends the drag and leaves the selection it built.
    release (row : I64) (col : I64),
    /// A LEFT CLICK, at a terminal cell.
    ///
    /// IT CARRIES THE CELL, NOT A PANE AND NOT A BYTE, because the model cannot answer
    /// either question: which pane a cell is in and which byte a cell names both come
    /// from the LAYOUT (`view.mo`'s pane rectangles), which the model does not hold.
    /// So the message is the raw fact and `commands.mo` resolves it, the same split the
    /// wheel follows.
    click (row : I64) (col : I64),
    /// THE MOUSE WHEEL, in NOTCHES: NEGATIVE up, POSITIVE down.
    ///
    /// NOTCHES RATHER THAN ROWS, so `[options] scroll_lines` can decide how far one
    /// travels. The terminal reports a notch and the message carries it verbatim;
    /// `commands.mo`'s `wheel_scrolled` multiplies by the option, because that is
    /// where the state (and therefore the setting) is in hand and a message built in
    /// this module has none.
    ///
    /// A MESSAGE OF ITS OWN RATHER THAN A SYNTHESIZED KEY. A terminal sends
    /// `scroll_up`/`scroll_down` with a row and column, and turning one into a
    /// `Ctrl-d` would lose BOTH facts: how many notches the wheel reported
    /// (terminals batch them into one event) and WHERE the pointer was -- which is
    /// the pane the user meant to scroll once there is more than one. So the wheel
    /// keeps its own shape and `commands.mo` decides.

    wheel_notches (notches : I64),
    /// The file picker's candidates arrived. THE SAME SPLIT AS
    /// `save_result`, FOR THE SAME REASON: `Cmd.perform`'s action cannot see
    /// or touch the state, so `IO.list_dir`'s answer travels back as a
    /// message and the pure `update` folds it in.
    ///
    /// `dir` rides along, and the paths are RELATIVE to it. Re-deriving the
    /// directory at fold time would read the process's cwd a second time,
    /// and the two readings are not the same question -- a listing taken in
    /// `..` is not a listing of `.`.
    picker_files (dir : String) (files : List String),
    /// A file finished reading for `:e <path>` / `picker_accept`. Same split,
    /// same reason: the read is a `Cmd.perform` action, so its answer comes
    /// back as a message and the pure `update` adds the buffer.
    file_opened (path : String) (text : String),
    /// A BRACKETED PASTE, verbatim: the terminal's whole paste between
    /// `ESC[200~` and `ESC[201~`, newlines included.
    ///
    /// A MESSAGE OF ITS OWN RATHER THAN A LIST OF KEY MESSAGES, and this is
    /// the whole reason it exists. `tui`'s decoder already refuses to break a
    /// paste into keystrokes (`Input.decode` emits one `Event.paste` with the
    /// content verbatim, and its `InputReader` accumulates one that arrives in
    /// pieces), because a pasted `\n` is text, not Enter, and a pasted Escape
    /// must not leave insert mode. Re-synthesising keys here would undo that
    /// decision one layer up: a pasted `:` would open the command line and a
    /// pasted `dd` would delete a line.
    ///
    /// Before this constructor existed, `on_event`'s catch-all folded a paste
    /// into `EditorMsg.tick` -- so pasting into ply did nothing at all while
    /// the terminal happily reported it. The arm in `update_step` is the other
    /// half of the fix.
    pasted (text : String)
}

/// `tui::App`'s `on_event : Event -> EditorMsg` (the plan's §3): keys and
/// resizes lift into the editor's own messages; everything else is a tick,
/// which the pure update ignores. A bare `EditorMsg.tick` in the default
/// arm would shadow same-named locals in older toolchains -- the plan's
/// constructor-name risk -- so the arm binds the event instead.
pub def on_event (e : Event) : EditorMsg :=
    match e {
        Event.key k => EditorMsg.key k,
        Event.resize r c => EditorMsg.resize r c,
        // THE WHEEL IS A SCROLL, NOT A KEY. Until this arm existed ply dropped
        // every mouse event (`_ => ply_tick_msg`), so scrolling a buffer with the
        // wheel did nothing at all -- the one input a terminal user reaches for
        // without thinking.
        Event.mouse m => ply_mouse_msg m,
        // A PASTE IS TEXT, AND IT USED TO BE A TICK. The decoder has been
        // producing `Event.paste` since the tui paste work landed, and this
        // catch-all was folding it into nothing: the terminal reported the
        // paste, the editor dropped it, and the only visible effect was the
        // absence of one. The arm is one line because the message carries the
        // content verbatim -- see `EditorMsg.pasted` on why it must not be
        // turned back into keys.
        Event.paste text => ply_pasted_msg text,
        _ => ply_tick_msg
    }

/// A pasted block, as a message -- built in its own def so no arm spells the
/// constructor inline (the constructor-shadowing rule this file follows for
/// every other message builder).
def ply_pasted_msg (text : String) : EditorMsg := EditorMsg.pasted text

/// One mouse event as a message: a wheel notch becomes `wheel_notches`, and every
/// other mouse event is a tick.
///
/// THE OTHER EVENTS ARE DROPPED DELIBERATELY, and this is the place to say why:
/// a click carries a row and a column, and turning it into a caret move needs the
/// pane LAYOUT (which rectangle was clicked), which `view.mo` computes and the
/// model does not hold. Synthesizing a key from a click without that is how an
/// editor ends up moving the caret in the wrong pane.
def ply_mouse_msg (m : MouseEvent) : EditorMsg :=
    match m {
        MouseEvent.scroll_up _r _c => ply_scroll_up_msg,
        MouseEvent.scroll_down _r _c => ply_scroll_down_msg,
        MouseEvent.press button row col => ply_press_msg button row col,
        MouseEvent.drag button row col => ply_drag_msg button row col,
        MouseEvent.release button row col => ply_release_msg button row col,
        _ => ply_tick_msg
    }

/// A drag: the left button extends the selection, and any other button is dropped (there
/// is no middle-drag paste or right-drag menu yet).
def ply_drag_msg (button : MouseButton) (row : I64) (col : I64) : EditorMsg :=
    match button {
        MouseButton.left => EditorMsg.drag row col,
        _ => ply_tick_msg
    }

/// A release: the left button ends the drag. Every button ends it, because an anchor left
/// behind by a release ply ignored would make the NEXT drag start in the wrong place.
def ply_release_msg (button : MouseButton) (row : I64) (col : I64) : EditorMsg :=
    let _unused : MouseButton := button in
    EditorMsg.release row col

/// A button press: a LEFT click is a caret placement, and every other button is
/// dropped (there is nothing a right or middle click should do yet).
///
/// A DRAG IS STILL IGNORED even though it carries a button: selection-by-drag needs the
/// anchor held across frames, which is state this message set does not have. Recorded as
/// a limitation rather than half-built.
def ply_press_msg (button : MouseButton) (row : I64) (col : I64) : EditorMsg :=
    match button {
        MouseButton.left => ply_click_msg row col,
        _ => ply_tick_msg
    }

/// A left click, as a message -- built in its own def so no arm spells the constructor.
def ply_click_msg (row : I64) (col : I64) : EditorMsg := EditorMsg.click row col

/// One notch up, as a message -- built in its own def so no match arm spells the
/// constructor inline (the constructor-shadowing risk this file records).
/// ONE NOTCH UP, not three rows: how far a notch travels is `[options] scroll_lines`,
/// which is the user's setting and therefore the state's -- a message built here has
/// no state to read. `commands.mo`'s `wheel_scrolled` does the multiplication, so a
/// config that sets the option moves the whole wheel rather than a fraction of it.
def ply_scroll_up_msg : EditorMsg := EditorMsg.wheel_notches (-1)

/// One notch down, by the same rule.
def ply_scroll_down_msg : EditorMsg := EditorMsg.wheel_notches 1

/// The tick message, built in its own def so `on_event`'s default arm
/// never spells the constructor inline.
def ply_tick_msg : EditorMsg := EditorMsg.tick

/// A named command: its name (what a `Binding` points at), a doc line,
/// and the Elm-style step. A single-constructor `type`, not a `struct`,
/// because its field holds a closure over the model (the plan's §3 note).
pub type Command {
    command (name : String) (doc : String) (run : EditorState -> Pair EditorState (Cmd EditorMsg))
}

/// The editor's whole model: the open buffers, the active one, the mode,
/// the pending key prefix, the binding tables, the status line, the
/// scroll, and the terminal size the view needs.
pub struct EditorState {
    /// Every open buffer. The active one is `active`'s index.
    docs : List Document,
    /// Which doc is focused.
    active : I64,
    /// The mode (runtime data -- Decision 3).
    mode : Mode,
    /// The key sequence so far, waiting for the rest of a chord.
    pending : List Key,
    /// The binding tables, data (Decision 4): the defaults, with
    /// `ply.toml`'s rows merged over them in Phase 5.
    bindings : List Binding,
    /// The one-line status message (what `:` commands print to).
    status : String,
    /// One `Selections` per open buffer, PARALLEL TO `docs`: the caret each
    /// view left in that buffer. `select_at` reads the focused entry.
    ///
    /// VIEW STATE, NOT BUFFER STATE. A caret stored on the `Document` would be
    /// shared by every view of that buffer, and Phase 8's splits show one buffer
    /// in two panes with a caret each. Keeping the list here is what lets a
    /// buffer be shown twice without the two carets meeting.
    ///
    /// PER BUFFER RATHER THAN ONE FOCUSED VALUE: switching buffers and back must
    /// return to the caret you left, which a single field silently loses.
    selections : List Selections,
    /// How the text area is DIVIDED, and which view is focused in it -- Phase 8's
    /// splits. `Option.none` is the unsplit editor, the ordinary case: an editor
    /// that has never been split pays one `match`, not a tree walk.
    ///
    /// THE PANE TREE, NOT A SECOND DOCUMENT LIST. A split is a second VIEW of a
    /// buffer, so `docs` is unchanged: two panes showing one file share its rope,
    /// its history and its version, and differ only in caret and scroll. That is
    /// why `:vsp` on an already-open file opens no second buffer.
    split : Option SplitTree,
    /// Which pane is focused, as the index `pane.mo`'s `panes_of` counts in.
    /// Meaningless when `split` is `none`, and 0 there by convention.
    focus : I64,
    /// The first visible row (the view scrolls it).
    scroll : I64,
    /// The first visible COLUMN of the text area -- horizontal scroll. The
    /// view clamps it around the primary head's column exactly as `scroll`
    /// is clamped around its line, so a caret past the text area's right
    /// margin is shown by moving the window rather than by painting the
    /// caret nowhere.
    hscroll : I64,
    /// Terminal geometry, kept in step by `EditorMsg.resize`.
    rows : I64,
    cols : I64,
    /// The yank/paste registers (the internal-register Known Limitation).
    /// The head is the most recent yank; `p` pastes it.
    registers : List String,
    /// The file picker's candidates, RELATIVE to `picker_dir`: what the last
    /// `IO.list_dir` answered, and what `Space f` filters. It lives on the
    /// state rather than in `Mode.picker` because it outlives the mode (a
    /// picker re-opened in the same directory starts from the same listing)
    /// and because the mode is rebuilt per keystroke.
    ///
    /// AN ABSOLUTE PATH IS NOT A REJECTION: `Path.is_absolute` decides, and
    /// a listing of `/` really is `/a`, `/b`.
    picker_files : List String,
    /// The directory `picker_files` names paths in. `""` means the process's
    /// own cwd, which is what the editor starts in.
    picker_dir : String,
    /// The last COMMITTED search -- the query `n`/`N` repeat. On the state
    /// rather than in `Mode.search` because it outlives the mode: `/foo`,
    /// Enter, Escape, and `n` still means "the next foo".
    search_query : String,
    /// Which way the last search ran, so `n` repeats it and `N` reverses it.
    /// `true` is forward (towards the buffer's end), the default a fresh `/`
    /// sets -- the same `n`/`N` rule every modal editor keeps.
    search_forward : Bool,
    /// THE ATTACHED LANGUAGE SERVERS, one per server the editor spawned.
    ///
    /// A LIST RATHER THAN ONE HANDLE, because a `languages.toml` can name different
    /// servers for different languages and a buffer in each should get answers from its
    /// own. `languages.toml`'s shared-table shape is what makes "one server, many
    /// languages" visible (`Languages.languages_for_server`), and an attachment records
    /// the languages it serves so a buffer can find it by name.
    ///
    /// THE HANDLE CANNOT LIVE IN `LspSession`: that record is `Copy` (a field-wise
    /// duplicate is sound because every field is an immutable value), while a `Child` is
    /// a live descriptor that must be spawned once and torn down once. So the handle is
    /// behind `Shared` here, and the session rides beside it.
    ///
    /// A `Ref` WOULD BE THE ALTERNATIVE, and it is deliberately not taken:
    /// `Ref (List Attachment)` would make `EditorState.init` an `IO` action and pull IO
    /// into the pure update, which is the split this whole mote is built on. `Copy`
    /// handles the duplicate instead.
    attachments : List Attachment,
    /// A `gd` answer whose file is NOT open yet: the read is a `Cmd.perform`,
    /// so the caret cannot be placed in this frame. `fold_file_opened` consumes
    /// it when the buffer arrives.
    ///
    /// THE PLACEMENT HAS TO BE REMEMBERED RATHER THAN THE ANSWER DISCARDED, and
    /// that is the whole reason `gd` used to report without moving: a jump whose
    /// target is another file cannot be applied until that file has been read,
    /// and a read is IO. The alternative -- re-asking the server when the buffer
    /// opens -- would send a second request for an answer already in hand.
    ///
    /// `Option.none` is the ordinary state, and it is cleared on every jump that
    /// lands, so a stale target can never outlive the one it was set for.
    pending_jump : Option LspJump,
    /// WHERE A DRAG STARTED: `(pane, byte)` while the left button is held, `none`
    /// otherwise.
    ///
    /// IT LIVES IN THE STATE BECAUSE A DRAG OUTLIVES A FRAME. A press, any number of
    /// drags and a release arrive as SEPARATE events, each folded on its own; nothing in
    /// the message carries "where the mouse went down", so the editor has to remember. A
    /// per-frame value (the hover box's scroll, say) could not: by the second drag the
    /// press is long gone.
    ///
    /// THE PANE IS PART OF IT, not just the byte, because a drag that wanders across a
    /// divider must stay anchored in the buffer it started in -- resolving each drag
    /// against the pane under the CURSOR would silently move the selection into a
    /// neighbouring buffer mid-drag.
    ///
    /// `Option.none` is the ordinary state: no button held.
    drag_anchor : Option (Pair I64 I64),
    /// THE PREVIOUS CLICK, as `(byte, frame)` -- what tells a DOUBLE click from two
    /// singles.
    ///
    /// A FRAME NUMBER, NOT A WALL-CLOCK TIME, and that is the honest choice here: the
    /// state is pure and `update` cannot read a clock, while the frame counter is already
    /// advanced once per tick (`ply_tick_ms`, 250 ms). Two clicks in ADJACENT frames are
    /// therefore at most a quarter second and at least a keystroke apart, which is the
    /// window a double click needs -- and `double_click_frames` states it as a number
    /// instead of leaving it implicit.
    ///
    /// THE BYTE IS PART OF IT: a double click means two clicks in the SAME PLACE. Two
    /// clicks a screen apart are two separate placements, however quick.
    last_click : Option (Pair I64 I64),
    /// A COUNTER ADVANCED ONCE PER TICK. The only clock the pure fold has, and it exists
    /// for `last_click` above: without it "how long ago" is unanswerable.
    frame : I64,
    /// THE FRAME A PENDING CHORD BEGAN ON, so the key guide can tell a chord
    /// still being typed from one the user has given up on.
    ///
    /// A SECOND USE OF THE FRAME COUNTER rather than a millisecond timer, and
    /// for the reason the comment above gives: the fold may not read a clock, so
    /// elapsed time has to be counted in ticks. One frame is `ply_tick_ms`
    /// (250 ms), which is also the shortest interval the loop can ever measure --
    /// a finer timeout would need a faster tick and would repaint an idle editor
    /// four times a second.
    ///
    /// MEANINGLESS UNLESS `pending` IS NON-EMPTY; `commands.mo` stamps it exactly
    /// when the prefix becomes non-empty and the guide clears it, the same
    /// lifecycle `pending` itself has.
    pending_frame : I64,

    /// THE FRAME NUMBER AT WHICH THE FRAME LAST CHANGED SOMETHING VISIBLE.
    ///
    /// THE ANSWER TO "SHOULD THE LOOP PAINT THIS TICK?", and it exists because a
    /// tick is the ONLY way an attached language server's output ever reaches the
    /// screen: `tick_ms` is 250 ms while a server is attached (a blocked loop
    /// would never read its stdout), so the loop wakes four times a second
    /// forever. With `App.app` -- which draws on every tick -- that was four full
    /// frames a second of re-lexing, re-styling, re-diffing an unchanged editor.
    ///
    /// A PURE PREDICATE CANNOT ANSWER IT FROM A DIFF, and this is why the field is
    /// a STAMP rather than a flag. `App.app_ticked`'s `tick_redraw` sees the model
    /// BEFORE the batch folds (`tui.mo`'s note), so a flag set by the fold would
    /// be read one tick late: the frame with the new diagnostic would be skipped
    /// and the one after would draw it. Comparing `frame` against this stamp is
    /// read on the SAME state, so a fold that bumps the stamp draws immediately
    /// and an idle tick draws nothing.
    ///
    /// WHAT BUMPS IT: everything the user can see move -- the status line, a mode,
    /// the scroll, the buffer, the diagnostics, a dialog. `commands.mo`'s
    /// `mark_visible` is the one stamp-writer, called from `update`'s wrapper so
    /// no command has to remember. A `lsp_idle` pump that found nothing does NOT
    /// bump it, which is the case that makes the field pay for itself.
    visible_frame : I64,

    /// The URIs the server has been TOLD about (`textDocument/didOpen`).
    ///
    /// A SET OF ANNOUNCEMENTS, NOT A SET OF BUFFERS. A server's world is made of
    /// URIs, not of buffer indices: a scratch buffer has no URI at all, and two
    /// buffers over one path would be ONE document to it. So the question this
    /// field answers is "have I already said this URI out loud?", which cannot be
    /// derived from `docs` without re-deriving a URI and guessing at the scratch
    /// case.
    ///
    /// WHY IT EXISTS. Before the lifecycle work only the buffer the editor
    /// STARTED on was announced -- the attach path was the only sender of
    /// `didOpen`. Every later `:e`, picker accept and `:bn` added a buffer the
    /// server had never heard of, so `gd`, hover and diagnostics silently did
    /// nothing in it. Announcing on every focus would fix that and is what a naive
    /// client does, but re-opening an already-open document is a protocol error
    /// the server is right to complain about; this set is what makes the
    /// announcement idempotent.
    ///
    /// `List.empty` is the ordinary state: no server attached, or a server that
    /// has been told about nothing yet.
    announced : List String,
    /// THE BYTE OFFSET THE COMPLETED WORD BEGAN AT, recorded when the completion
    /// request went out.
    ///
    /// ON THE STATE RATHER THAN THE MODE because the answer has not arrived yet: the
    /// mode is only entered when the answer lands (`open_completion_box`), and a
    /// second field on the mode would have to be filled at a moment the mode does not
    /// exist. It is meaningless outside a completion request, and the next request
    /// overwrites it.
    completion_start : I64,
    /// The `[lsp]` server command from `config.toml`, when the file names one.
    ///
    /// ON THE STATE RATHER THAN READ WHERE IT IS NEEDED: `main.mo` attaches the server
    /// before the loop starts, and the config has already been merged by then -- so the
    /// answer travels with the state instead of being re-derived from the file.
    lsp_command : Option LspCommand,
    /// The `[options]` settings from `config.toml`, already resolved against the
    /// defaults (`Config.options_of_all`).
    ///
    /// ON THE STATE, NOT READ PER FRAME: the config file is IO and `view.mo` is a
    /// pure function of the state, so the resolved options have to be part of the
    /// state or the view could not consult them at all. `Options.default` is what a
    /// `ply` with no `config.toml` carries, so every reader can use the field
    /// without asking whether a config existed.
    options : Options,

    /// THE LANGUAGE REGISTRY from `languages.toml`, already merged (`global` file,
    /// then project file).
    ///
    /// ON THE STATE FOR THE SAME REASON `options` IS: the file is IO, `view.mo` is a
    /// pure function of the state, and the highlighter needs a `LanguageConfig` for
    /// every row it paints. `Languages.empty` is what a `ply` with no
    /// `languages.toml` carries, and every reader has to cope with that -- the
    /// built-in `monad`/`text` tables are the fallback, so an unconfigured editor
    /// looks exactly as it did.
    languages : Languages
}

/// The one `EditorState` constructor (the plan's two-host struct-literal
/// risk: a literal that omits a field checks clean and reads garbage at
/// runtime, so the field list lives in exactly one place). One document,
/// normal mode, a bare cursor, the default bindings.
pub def EditorState.init (doc : Document) (rows : I64) (cols : I64) : EditorState :=
    let docs : List Document := List.cons doc List.empty in
    let sels : List Selections := List.cons (Selections.cursor 0) List.empty in
    { docs := docs,
        active := 0,
        mode := Mode.normal,
        pending := List.empty,
        bindings := Keymap.default_bindings,
        status := "",
        selections := sels,
        split := Option.none,
        focus := 0,
        scroll := 0,
        hscroll := 0,
        rows := rows,
        cols := cols,
        registers := List.empty,
        picker_files := List.empty,
        picker_dir := "",
        search_query := "",
        search_forward := true,
        attachments := List.empty,
        pending_jump := Option.none,
        drag_anchor := Option.none,
        last_click := Option.none,
        frame := 0,
        pending_frame := 0,
        visible_frame := 0,
        announced := List.empty,
        completion_start := 0,
        lsp_command := Option.none,
        options := Options.default,
        languages := Languages.empty }

/// The active document, or none when the state holds no buffer (the
/// editor always has one; the `Option` keeps the accessor total).
pub def EditorState.active_doc (st : EditorState) : Option Document :=
    match st {
        { docs, active, .. } => ply_nth_doc docs active
    }

#[terminating]
def ply_nth_doc (docs : List Document) (i : I64) : Option Document :=
    match docs {
        List.empty => Option.none,
        List.cons one rest =>
            if I64.beq i 0 then Option.some one else ply_nth_doc rest (i - 1)
    }

/// The state with its active document replaced, for the update's edit
/// path. The one place a doc swap happens, so the docs list is rebuilt
/// here and nowhere else.
pub def EditorState.with_active_doc (st : EditorState) (doc : Document) : EditorState :=
    // Field reads go through the accessors, not a record pattern: a
    // `{ field, .. }` pattern on this struct is a self-hosted checker
    // failure (the same class the toolkit tests record for `#[test]`
    // defs), and the accessors exist anyway. `EditorState` is `Copy`.
    let docs : List Document := EditorState.docs_of st in
    let active : I64 := EditorState.active_of st in
    ply_state_with_docs st (ply_replace_doc docs active doc)

/// The update-base bind: the record update's base is a local here, not a
/// call expression.
def ply_state_with_docs (st : EditorState) (docs : List Document) : EditorState :=
    { st with docs := docs }

/// The docs field, read once.
pub def EditorState.docs_of (st : EditorState) : List Document :=
    match st { { docs, .. } => docs }

/// The active field, read once.
pub def EditorState.active_of (st : EditorState) : I64 :=
    match st { { active, .. } => active }

#[terminating]
def ply_replace_doc (docs : List Document) (i : I64) (doc : Document) : List Document :=
    match docs {
        List.empty => List.cons doc List.empty,
        List.cons one rest =>
            if I64.beq i 0
            then List.cons doc rest
            else List.cons one (ply_replace_doc rest (i - 1) doc)
    }

/// How many buffers are open. The buffer list's arithmetic
/// (`:bn`/`:bp`) wraps with this.
#[terminating]
pub def EditorState.doc_count (st : EditorState) : I64 :=
    ply_doc_count_go (EditorState.docs_of st)

#[terminating]
def ply_doc_count_go (docs : List Document) : I64 :=
    match docs {
        List.empty => 0,
        List.cons _ rest => 1 + ply_doc_count_go rest
    }

/// The state focused on buffer `i`, clamped into `[0, doc_count)`. The one
/// place `active` moves, so `:bn`/`:bp`/`:e` cannot disagree about which
/// buffer is focused.
pub def EditorState.with_active (st : EditorState) (i : I64) : EditorState :=
    let count : I64 := EditorState.doc_count st in
    let bounded : I64 := if i < 0 then 0 else if Bool.not (i < count) then count - 1 else i in
    // THE CARET NEEDS NO CARRYING: it is stored per buffer (`selections`), so
    // focusing another buffer focuses that buffer's own entry. That is the whole
    // reason the list is parallel to `docs` rather than one focused value -- this
    // def stays a bound and a store, and switching back returns to the caret you
    // left with no bookkeeping at all.
    { st with active := bounded }

/// The index of the buffer whose path is `path`, or `none` when no open
/// buffer came from there. `:e` uses it to FOCUS rather than re-read: opening
/// the same file twice would give two buffers whose saves overwrite each
/// other, which is the one thing a multi-buffer editor must not do.
#[terminating]
pub def EditorState.index_of_path (st : EditorState) (path : String) : Option I64 :=
    ply_index_of_path (EditorState.docs_of st) path 0

#[terminating]
def ply_index_of_path (docs : List Document) (path : String) (i : I64) : Option I64 :=
    match docs {
        List.empty => Option.none,
        List.cons one rest =>
            if Document.has_path one path
            then Option.some i
            else ply_index_of_path rest path (i + 1)
    }

/// The state with a buffer appended at the end. The new buffer is NOT
/// focused -- the caller decides, because `:e` focuses and a future split
/// view would not.
pub def EditorState.with_doc_added (st : EditorState) (doc : Document) : EditorState :=
    // THE NEW BUFFER GETS ITS OWN CARET, appended so the two lists stay
    // parallel: a state with more buffers than carets would read a cursor at 0
    // for the new one, which is the right default but loses the invariant the
    // pair is supposed to have. `EditorState` is `Copy`.
    let grown : EditorState :=
        ply_state_with_docs st
            (List.append (EditorState.docs_of st)
                (List.cons doc List.empty)) in
    ply_with_selections grown
        (List.append (EditorState.selections_all_of st)
            (List.cons (Selections.cursor 0) List.empty))

/// The state with buffer `i` REMOVED, and the two parallel lists kept in step.
///
/// THE PAIR IS WHY THIS IS ONE DEF. `docs` and `selections` are parallel by
/// construction (`with_doc_added` appends to both), so a removal that touched
/// only one would leave every later buffer paired with the WRONG caret -- a bug
/// that reads as "my cursor jumped to the previous file's position", with nothing
/// pointing at the buffer list. `with_docs` exists for the wholesale case and
/// deliberately does not touch `selections`; this is the incremental one.
///
/// THE ACTIVE INDEX IS CLAMPED, not just decremented: closing the LAST buffer
/// must leave the editor on the new last one, and closing a buffer BEFORE the
/// active one must move the focus with it. `with_active` already clamps, so the
/// arithmetic is a subtraction and the clamp is the invariant.
///
/// THE LAST BUFFER CANNOT BE REMOVED. An editor with no buffer has nowhere to
/// draw, so `doc_count` 1 is `none` and the caller refuses -- the same rule
/// `close_pane_at` states for the last pane.
pub def EditorState.without_doc (st : EditorState) (i : I64) : Option EditorState :=
    if I64.beq (EditorState.doc_count st) 1
    then Option.none
    else Option.some (ply_doc_removed st i)

/// The removal itself, for a state known to hold more than one buffer.
///
/// STAGED RATHER THAN ONE `let` CHAIN: a chain whose last step is an `if` is the
/// shape this checker reports as a parse error at the enclosing `def` (the
/// mote's rule -- give each stage its own def), and the two list removals and the
/// index rebase are three separate questions anyway.
def ply_doc_removed (st : EditorState) (i : I64) : EditorState :=
    let shrunk : EditorState := ply_docs_removed st i in
    let repacked : EditorState := ply_sels_removed shrunk i in
    ply_active_rebased st repacked i

/// The `docs` list with entry `i` dropped.
def ply_docs_removed (st : EditorState) (i : I64) : EditorState :=
    ply_state_with_docs st (ply_remove_at (EditorState.docs_of st) i 0)

/// The `selections` list with entry `i` dropped.
def ply_sels_removed (st : EditorState) (i : I64) : EditorState :=
    ply_with_selections st (ply_remove_sel_at (EditorState.selections_all_of st) i 0)

/// The active index moved down when the removal was before it, and CLAMPED
/// afterwards in both branches.
///
/// THE CLAMP IS NOT REDUNDANT: closing the buffer you were ON (`i == active`)
/// leaves the index untouched arithmetically, but the list is now one shorter, so
/// an unclamped read would name a buffer that no longer exists. `with_active` is
/// the one place that bounds the index, so both branches go through it -- the
/// arithmetic decides WHERE, the clamp decides THAT IT EXISTS.
def ply_active_rebased (before : EditorState) (st : EditorState) (i : I64) : EditorState :=
    let active : I64 := EditorState.active_of before in
    let wanted : I64 := if i < active then active - 1 else active in
    EditorState.with_active st wanted

/// `docs` with the entry at `i` dropped (`at` is the running index).
#[terminating]
def ply_remove_at (docs : List Document) (i : I64) (at : I64) : List Document :=
    match docs {
        List.empty => List.empty,
        List.cons one rest =>
            if I64.beq at i
            then rest
            else List.cons one (ply_remove_at rest i (at + 1))
    }

/// `sels` with the entry at `i` dropped -- `ply_remove_at`'s twin, so the two
/// parallel lists cannot be removed from by different rules.
#[terminating]
def ply_remove_sel_at (sels : List Selections) (i : I64) (at : I64) : List Selections :=
    match sels {
        List.empty => List.empty,
        List.cons one rest =>
            if I64.beq at i
            then rest
            else List.cons one (ply_remove_sel_at rest i (at + 1))
    }

/// The state with its whole buffer list replaced -- the one swap, for a
/// consumer that builds the list itself (a session restore).
pub def EditorState.with_docs (st : EditorState) (docs : List Document) : EditorState :=
    { st with docs := docs }

/// The state with the mode set and the pending prefix cleared -- the
/// common end of every mode-switching command.
///
/// A MODE CHANGE IS THE END OF A CHORD, and that is right for almost every caller:
/// `:` and `/` and the picker all begin from a chord the user has finished with.
/// The one exception is `with_mode_keeping_pending`, below.
pub def EditorState.with_mode (st : EditorState) (m : Mode) : EditorState :=
    { st with mode := m, pending := List.empty }

/// The state with the mode set and the pending chord KEPT -- for the one mode that
/// exists to EXPLAIN a chord rather than consume it.
///
/// `Mode.help` is a picture of what follows a prefix, so the prefix has to outlive
/// it: `types.mo` states the contract ("`Space` must keep working as a prefix after
/// the box appears, or idling would have broken the very keys it is describing").
/// Opening the box through `with_mode` cleared `pending` and broke exactly that --
/// after the box appeared, `w` resolved as a bare `w` (`select_next_word`) rather
/// than `Space w` (`write`), and with nothing pending no timeout could ever expire
/// it. `commands.mo`'s `open_due_guide` is the only caller.
pub def EditorState.with_mode_keeping_pending (st : EditorState) (m : Mode) : EditorState :=
    { st with mode := m }

/// The state with a status line, for the commands that report.
pub def EditorState.with_status (st : EditorState) (msg : String) : EditorState :=
    { st with status := msg }

/// The mode field, read once.
pub def EditorState.mode_of (st : EditorState) : Mode :=
    match st { { mode, .. } => mode }

/// The command line `Mode.command` carries: the text between the `:` and the
/// cursor. `""` in every other mode, so a caller need not match the mode to
/// ask the question -- the same totality `EditorState.scroll_of` has.
///
/// THE LINE LIVES IN THE MODE, not in a field of its own. `Mode.command` was
/// declared with a `line` payload in Phase 1 for exactly this: a second field
/// would be a second truth about whether the editor is on a command line, and
/// `Mode`'s payload already answers that. `EditorState.with_mode` clears the
/// pending chord, which command mode has none of anyway.
pub def EditorState.cmd_line_of (st : EditorState) : String :=
    match EditorState.mode_of st {
        Mode.command line => line,
        _ => ""
    }

/// The search line `Mode.search` carries: the query as typed. `""` in every
/// other mode -- the total reading `cmd_line_of` states. NOTE the difference
/// from `search_query_of`: this is the line being typed, that is the query
/// `n`/`N` repeat.
pub def EditorState.search_line_of (st : EditorState) : String :=
    match EditorState.mode_of st {
        Mode.search query => query,
        _ => ""
    }

/// The picker's filter as typed -- `""` in every other mode.
pub def EditorState.picker_query_of (st : EditorState) : String :=
    match EditorState.mode_of st {
        Mode.picker query _ => query,
        _ => ""
    }

/// The picker's highlighted row -- `0` in every other mode.
pub def EditorState.picker_selected_of (st : EditorState) : I64 :=
    match EditorState.mode_of st {
        Mode.picker _ sel => sel,
        _ => 0
    }

/// The picker's candidates, relative to `picker_dir`.
pub def EditorState.picker_files_of (st : EditorState) : List String :=
    match st { { picker_files, .. } => picker_files }

/// The directory the picker's candidates are relative to (`""` is the cwd).
pub def EditorState.picker_dir_of (st : EditorState) : String :=
    match st { { picker_dir, .. } => picker_dir }

/// The state with the picker's listing set: the fold of
/// `EditorMsg.picker_files`. Both halves move in one def so a listing and the
/// directory it names cannot come from different reads.
pub def EditorState.with_picker_files (st : EditorState) (dir : String) (files : List String)
    : EditorState :=
    { st with picker_files := files, picker_dir := dir }

/// The last committed search, read once.
pub def EditorState.search_query_of (st : EditorState) : String :=
    match st { { search_query, .. } => search_query }

/// The last search's direction: `true` forward.
pub def EditorState.search_forward_of (st : EditorState) : Bool :=
    match st { { search_forward, .. } => search_forward }

/// The state with the committed search -- what Enter on the `/` line does.
/// The query and its direction move together: a search that ran one way and
/// remembered another would make `n` repeat the wrong search.
pub def EditorState.with_search (st : EditorState) (query : String) (forward : Bool)
    : EditorState :=
    { st with search_query := query, search_forward := forward }

/// The pending key prefix, read once.
pub def EditorState.pending_of (st : EditorState) : List Key :=
    match st { { pending, .. } => pending }

/// The state with the pending prefix set.
pub def EditorState.with_pending (st : EditorState) (keys : List Key) : EditorState :=
    { st with pending := keys }

/// The binding tables, read once.
pub def EditorState.bindings_of (st : EditorState) : List Binding :=
    match st { { bindings, .. } => bindings }

/// The state with a binding table -- what a `ply.toml` layer produces, and the
/// one place a table swap happens, so `bindings` is rebuilt here and nowhere
/// else (the same rule `with_active_doc` states for `docs`).
///
/// THE TABLE IS THE WHOLE TABLE, not a delta: the caller composes the layers
/// (`Config.bindings_of_all` with the defaults first), because the keymap's
/// LAST-match rule is what makes a later row win and this module has no
/// business re-deciding it.
pub def EditorState.with_bindings (st : EditorState) (bs : List Binding) : EditorState :=
    { st with bindings := bs }

/// EVERY attached server, read once.
pub def EditorState.attachments_of (st : EditorState) : List Attachment :=
    match st { { attachments, .. } => attachments }

/// The attachment serving `language`, or the FIRST attachment when none serves it.
///
/// THE FALLBACK IS THE PRE-SHARED-SERVER BEHAVIOUR, kept on purpose: a buffer whose
/// language no `languages.toml` row claims is the ordinary case (a `.txt` file, or a
/// language the user never configured), and answering `none` there would take LSP away
/// from exactly the people who set one server up and did not enumerate every language.
/// One attachment serves every language; two, and a buffer gets its own or the first.
pub def EditorState.attachment_for (st : EditorState) (language : String) : Option Attachment :=
    match EditorState.attachment_named st language {
        Option.none => EditorState.attachment_first st,
        Option.some a => Option.some a
    }

/// The attachment whose language list contains `language`.
pub def EditorState.attachment_named (st : EditorState) (language : String)
    : Option Attachment :=
    EditorState.attachment_named_in (EditorState.attachments_of st) language

#[terminating]
def EditorState.attachment_named_in (as : List Attachment) (language : String)
    : Option Attachment :=
    match as {
        List.empty => Option.none,
        List.cons one rest =>
            if List.contains_by String.beq language (Attachment.languages_of one)
            then Option.some one
            else EditorState.attachment_named_in rest language
    }

/// The first attachment, or `none`.
pub def EditorState.attachment_first (st : EditorState) : Option Attachment :=
    match EditorState.attachments_of st {
        List.empty => Option.none,
        List.cons one _ => Option.some one
    }

/// The language of the buffer in focus, or `""` when there is no buffer. `""` never
/// matches a real language name, so a scratch buffer falls back to the first attachment.
pub def EditorState.active_language (st : EditorState) : String :=
    match EditorState.active_doc st {
        Option.none => "",
        Option.some doc => Document.language_of doc
    }

/// The LSP session of the server serving the ACTIVE buffer's language, or `none` when
/// nothing is attached.
///
/// THE ACTIVE BUFFER'S SERVER, not "the" server: with two servers attached a `gd` in a
/// Rust buffer must ask rust-analyzer and one in a Monad buffer must ask `monad lsp`, and
/// the active document is what decides which. Every caller of this def is asking on
/// behalf of the buffer the user is looking at, so the lookup belongs here rather than at
/// twenty call sites.
pub def EditorState.lsp_session_of (st : EditorState) : Option LspSession :=
    match EditorState.attachment_for st (EditorState.active_language st) {
        Option.none => Option.none,
        Option.some a => Option.some (Attachment.session_of a)
    }

/// The state with `session` folded into the attachment serving the active buffer's
/// language.
///
/// A SESSION WITH NO ATTACHMENT CREATES A TRANSPORT-LESS ONE, on the active language.
/// That is not a convenience: a session genuinely precedes its process (the handshake
/// value is built, folded and tested with no `Child` anywhere), and a state that dropped
/// such a session would make `with_lsp_update` a no-op exactly when a caller is preparing
/// one. The attachment records `Option.none` as its transport, so every send path reports
/// the honest "no process" rather than pretending.
pub def EditorState.with_lsp_session (st : EditorState) (session : LspSession) : EditorState :=
    EditorState.with_lsp_session_for st (EditorState.active_language st) session

/// The state with `session` recorded on the attachment serving `language`, creating a
/// transport-less attachment when there is none.
pub def EditorState.with_lsp_session_for (st : EditorState) (language : String)
    (session : LspSession) : EditorState :=
    match EditorState.attachment_for st language {
        Option.none => EditorState.with_attachment st (EditorState.fresh_attachment language session),
        Option.some a => EditorState.with_attachment_replaced st a session
    }

/// A transport-less attachment for `language`: the shape a session takes before a process
/// exists, and the shape a test drives.
def EditorState.fresh_attachment (language : String) (session : LspSession) : Attachment :=
    let langs : List String :=
        if String.is_empty language then List.empty else List.cons language List.empty in
    { server := language, languages := langs, transport := Option.none, session := session }

/// Replace the attachment whose server is `a`'s, leaving the others in place.
#[partial]
def EditorState.with_attachment_replaced (st : EditorState) (a : Attachment)
    (session : LspSession) : EditorState :=
    let name : String := Attachment.server_of a in
    { st with attachments := EditorState.attachments_replacing (EditorState.attachments_of st)
        name session }

#[terminating]
def EditorState.attachments_replacing (as : List Attachment) (server : String)
    (session : LspSession) : List Attachment :=
    match as {
        List.empty => List.empty,
        List.cons one rest =>
            if String.beq (Attachment.server_of one) server
            then List.cons (Attachment.with_session one session)
                (EditorState.attachments_replacing rest server session)
            else List.cons one (EditorState.attachments_replacing rest server session)
    }

/// `a` with `session` in place of its own.
pub def Attachment.with_session (a : Attachment) (session : LspSession) : Attachment :=
    { server := a.server, languages := a.languages, transport := a.transport,
        session := session }

/// `a` with no process: the state a session is in before a server was spawned, and after
/// one was torn down.
pub def Attachment.without_transport (a : Attachment) : Attachment :=
    { server := a.server, languages := a.languages, transport := Option.none,
        session := a.session }

/// The transport of the server serving the ACTIVE buffer's language -- what
/// `lsp_transport_gate` checks before it can send anything.
///
/// A TRANSPORT-LESS ATTACHMENT ANSWERS `none`, so a session with no process reads exactly
/// like no session at all to every send path: that is the honest answer, and it is why
/// the two `Option`s flatten into one.
pub def EditorState.transport_of (st : EditorState) : Option (Shared Child) :=
    match EditorState.attachment_for st (EditorState.active_language st) {
        Option.none => Option.none,
        Option.some a => Attachment.transport_of a
    }

/// The state with one more attachment: a server that has handshaked and serves
/// `languages`. Called once per server by the IO half, right after
/// `LspTransport.start` succeeds and the handshake answers `ready`.
pub def EditorState.with_attachment (st : EditorState) (a : Attachment) : EditorState :=
    { st with attachments := List.append (EditorState.attachments_of st)
        (List.cons a List.empty) }

/// The state with a running server's handle, serving `language` only.
///
/// THE SINGLE-LANGUAGE FORM, kept because it is what a caller that has just spawned one
/// server knows: a new attachment serving `language`, with a fresh session. A caller with
/// the registry in hand should prefer `Languages.languages_for_server` and
/// `EditorState.with_attachment`.
def EditorState.with_transport_for (st : EditorState) (language : String)
    (t : Shared Child) (session : LspSession) : EditorState :=
    let a : Attachment :=
        { server := language, languages := List.cons language List.empty,
            transport := Option.some t, session := session } in
    EditorState.with_attachment st a

/// The state with a running server's handle, on the attachment serving the active
/// buffer's language. Called once, by the IO half, right after `LspTransport.start`
/// succeeds and the handshake answers `ready`.
pub def EditorState.with_transport (st : EditorState) (t : Shared Child) : EditorState :=
    EditorState.with_transport_for st (EditorState.active_language st) t
        (LspSession.new (EditorState.rows_of st) (EditorState.cols_of st))

/// The state with its LSP session FOLDED: `f` runs over the current session
/// (or a fresh one, when `none`), so `lsp_frame`'s fold cannot forget to write
/// the result back.
///
/// A FOLD WITH NO ATTACHMENT CHANGES NOTHING, rather than inventing a session with no
/// process behind it: a session whose every request would report "not started" is not a
/// session, and creating one would make `lsp_session_of` answer `some` on an LSP-less
/// run.
pub def EditorState.with_lsp_update (st : EditorState) (f : LspSession -> LspSession)
    : EditorState :=
    match EditorState.attachment_for st (EditorState.active_language st) {
        Option.none => st,
        Option.some a => EditorState.with_lsp_session st (f (Attachment.session_of a))
    }

/// The jump waiting for its file to open, or `none`.
pub def EditorState.pending_jump_of (st : EditorState) : Option LspJump :=
    match st { { pending_jump, .. } => pending_jump }

/// The state with a jump remembered -- what `gd` sets when its target is a file
/// that is not open yet.
pub def EditorState.with_pending_jump (st : EditorState) (j : LspJump) : EditorState :=
    { st with pending_jump := Option.some j }

/// The state with no jump remembered. The ONE way to clear it, so a landing
/// and a failed open both spell it the same.
pub def EditorState.without_pending_jump (st : EditorState) : EditorState :=
    { st with pending_jump := Option.none }

/// The previous click, as `(byte, frame)`, read once.
pub def EditorState.last_click_of (st : EditorState) : Option (Pair I64 I64) :=
    match st { { last_click, .. } => last_click }

/// The state with the previous click recorded.
pub def EditorState.with_last_click (st : EditorState) (click : Option (Pair I64 I64))
    : EditorState :=
    { st with last_click := click }

/// The frame counter, read once.
pub def EditorState.frame_of (st : EditorState) : I64 :=
    match st { { frame, .. } => frame }

/// The state with the frame counter set.
pub def EditorState.with_frame (st : EditorState) (n : I64) : EditorState :=
    { st with frame := n }

/// The frame a pending chord began on, read once.
pub def EditorState.pending_frame_of (st : EditorState) : I64 :=
    match st { { pending_frame, .. } => pending_frame }

/// The state with the chord's start frame set.
pub def EditorState.with_pending_frame (st : EditorState) (n : I64) : EditorState :=
    { st with pending_frame := n }

/// The frame at which the screen last changed, read once.
pub def EditorState.visible_frame_of (st : EditorState) : I64 :=
    match st { { visible_frame, .. } => visible_frame }

/// The state with the visible-change stamp set -- `commands.mo`'s `mark_visible`
/// is the only writer, and `on_event`'s `tick_redraw` is the only reader.
pub def EditorState.with_visible_frame (st : EditorState) (n : I64) : EditorState :=
    { st with visible_frame := n }

/// Whether the screen changed SINCE THE LAST TICK, as the loop's paint gate asks
/// it: the visible-change stamp is the current frame.
///
/// THE STAMP IS READ AGAINST `frame`, NOT AGAINST A SECOND COUNTER, because
/// `frame` is bumped exactly once per tick (`commands.mo`'s `EditorMsg.tick`
/// arm) and every visible change between two ticks stamps the frame it happened
/// on. So "did anything visible happen since the last tick" is "is the stamp
/// this frame's number", and an idle tick -- which bumps `frame` and nothing
/// else -- answers false.
///
/// WHAT THIS DEFENDS: a keystroke is never dropped by the gate, because a
/// non-tick batch always draws (`App.should_draw` checks `has_non_tick` first);
/// this predicate is consulted for tick-only batches alone.
pub def EditorState.changed_this_frame (st : EditorState) : Bool :=
    I64.beq (EditorState.visible_frame_of st) (EditorState.frame_of st)

/// Where a drag started, read once.
pub def EditorState.drag_anchor_of (st : EditorState) : Option (Pair I64 I64) :=
    match st { { drag_anchor, .. } => drag_anchor }

/// The state with a drag anchor, or without one.
pub def EditorState.with_drag_anchor (st : EditorState) (anchor : Option (Pair I64 I64))
    : EditorState :=
    { st with drag_anchor := anchor }

/// The URIs the server has been told about, read once.
pub def EditorState.announced_of (st : EditorState) : List String :=
    match st { { announced, .. } => announced }

/// The state with `uri` recorded as announced. IDEMPOTENT: announcing a URI the
/// server already knows changes nothing, so a repeat focus costs a list walk and
/// never a second `didOpen`.
pub def EditorState.with_announced (st : EditorState) (uri : String) : EditorState :=
    if List.contains_by String.beq uri (EditorState.announced_of st)
    then st
    else
        let grown : List String :=
            List.append (EditorState.announced_of st)
                (List.cons uri List.empty) in
        { st with announced := grown }

/// The state with `uri` FORGOTTEN -- `didClose`'s half, so a buffer closed and
/// re-opened is announced again rather than believed to be known.
pub def EditorState.forget_announced (st : EditorState) (uri : String) : EditorState :=
    { st with announced := ply_without_str (EditorState.announced_of st) uri }

/// `xs` with every occurrence of `target` dropped.
#[terminating]
def ply_without_str (xs : List String) (target : String) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons one rest =>
            if String.beq one target
            then ply_without_str rest target
            else List.cons one (ply_without_str rest target)
    }

/// The yank registers, read once.
pub def EditorState.registers_of (st : EditorState) : List String :=
    match st { { registers, .. } => registers }

/// The state with the registers set.
pub def EditorState.with_registers (st : EditorState) (regs : List String) : EditorState :=
    { st with registers := regs }

/// The state with the FOCUSED view's selections replaced -- the one way a caret
/// moves. An edit still goes through `transaction.mo`'s apply (which commits a
/// revision); this is the selection-only swap, so no history moves.
///
/// IT REPLACES THE ACTIVE ENTRY of the per-buffer list, so the caret belongs to
/// the buffer it was moved in and the other open buffers keep theirs.
pub def EditorState.with_selections (st : EditorState) (sel : Selections) : EditorState :=
    let sels : List Selections := EditorState.selections_all_of st in
    let active : I64 := EditorState.active_of st in
    ply_with_selections st (ply_replace_at sels active sel)

/// The update-base bind: the record update's base is a local here, not a call
/// expression (the same rule `ply_state_with_docs` follows).
def ply_with_selections (st : EditorState) (sels : List Selections) : EditorState :=
    { st with selections := sels }

/// The FOCUSED view's selections: what `view.mo` merges onto rows and what every
/// motion moves.
pub def EditorState.selections_of (st : EditorState) : Selections :=
    ply_sel_at (EditorState.selections_all_of st)
        (EditorState.active_of st)

/// The pane tree, or `none` for the unsplit editor.
pub def EditorState.split_of (st : EditorState) : Option SplitTree :=
    match st { { split, .. } => split }

/// The state with a pane tree. The focused index is left alone: `:vsp` grows the
/// tree and must keep the pane you were in focused.
pub def EditorState.with_split (st : EditorState) (tree : SplitTree) : EditorState :=
    { st with split := Option.some tree }

/// The state with NO pane tree: `:only`, and the shape every unsplit frame
/// renders as a single buffer.
pub def EditorState.without_split (st : EditorState) : EditorState :=
    { st with split := Option.none, focus := 0 }

/// The focused pane's index.
pub def EditorState.focus_of (st : EditorState) : I64 :=
    match st { { focus, .. } => focus }

/// The state with a different pane focused.
pub def EditorState.with_focus (st : EditorState) (i : I64) : EditorState :=
    { st with focus := i }

/// The whole per-buffer list. Needed by the two places that carry carets across
/// a buffer-list change: `with_active` and `with_doc_added`.
pub def EditorState.selections_all_of (st : EditorState) : List Selections :=
    match st { { selections, .. } => selections }

/// The `i`th entry, or a cursor at 0 for a state whose list is shorter than its
/// buffers (a hand-made test state, or one built before a buffer was added).
pub def ply_sel_at (sels : List Selections) (i : I64) : Selections :=
    match ply_nth_sel sels i {
        Option.some s => s,
        Option.none => Selections.cursor 0
    }

#[terminating]
def ply_nth_sel (sels : List Selections) (i : I64) : Option Selections :=
    match sels {
        List.empty => Option.none,
        List.cons one rest => if i < 1 then Option.some one else ply_nth_sel rest (i - 1)
    }

/// `sels` with entry `i` replaced. A SHORT LIST IS EXTENDED rather than refused:
/// a state whose list predates a buffer must still accept a caret for it.
#[terminating]
def ply_replace_at (sels : List Selections) (i : I64) (sel : Selections)
    : List Selections :=
    match sels {
        List.empty =>
            if i < 1
            then List.cons sel List.empty
            else List.cons (Selections.cursor 0) (ply_replace_at List.empty (i - 1) sel),
        List.cons one rest =>
            if i < 1
            then List.cons sel rest
            else List.cons one (ply_replace_at rest (i - 1) sel)
    }

/// The state with the scroll set. The view CLAMPS it around the primary
/// head's line (`View.first_visible`), so a caller can hand it anything
/// -- the stored value is the baseline, the clamp is the guarantee.
pub def EditorState.with_scroll (st : EditorState) (line : I64) : EditorState :=
    { st with scroll := line }

/// The scroll field, read once. The view CLAMPS it (a cursor below the
/// window pulls it down, one above pulls it up) rather than trusting the
/// stored value: a resize or a jump can leave `scroll` naming a window
/// the cursor is not in, and the view is where the geometry lives.
pub def EditorState.scroll_of (st : EditorState) : I64 :=
    match st { { scroll, .. } => scroll }

/// The state with the horizontal scroll set. Like `with_scroll`, the view
/// CLAMPS it around the primary head's column (`View.left_col`), so the
/// stored value is a baseline and the clamp is the guarantee -- a horizontal
/// scroll command can hand it anything, and the caret stays on screen.
pub def EditorState.with_hscroll (st : EditorState) (col : I64) : EditorState :=
    { st with hscroll := col }

/// The horizontal scroll field, read once. A negative stored value is
/// clamped to 0 by the reader: there is no text left of column 0.
pub def EditorState.hscroll_of (st : EditorState) : I64 :=
    match st { { hscroll, .. } => hscroll }

/// The rows field, read once.
pub def EditorState.rows_of (st : EditorState) : I64 :=
    match st { { rows, .. } => rows }

/// The cols field, read once.
pub def EditorState.cols_of (st : EditorState) : I64 :=
    match st { { cols, .. } => cols }

/// The status field, read once.
pub def EditorState.status_of (st : EditorState) : String :=
    match st { { status, .. } => status }

/// `EditorState` is a pure data record over persistent structures, so a
/// duplicate of the VALUE is the correct duplicate -- the same reading
/// `Copy Rope` records (`rope.mo`), and the same reason `Selection`/
/// `Change` carry instances (`instances.mo`). The list fields are rebuilt
/// rather than shared: `init/src/copy.mo`'s absent list is about the
/// cells a mutation could alias, and nothing here mutates, but the
/// honest duplicate still walks them.
///
/// The update reads the state several times per keystroke (mode, pending,
/// bindings, the doc itself), which the affine rule would otherwise make
/// a `Shared` share at every read site; the instance licenses the reads
/// instead, which is what it is for.
pub instance Copy EditorState {
    def copy (st : EditorState) : Pair EditorState EditorState :=
        match st {
            { docs, active, mode, pending, bindings, status, selections, split, focus,
                scroll, hscroll, rows, cols, registers, picker_files, picker_dir,
                search_query, search_forward, attachments, pending_jump, drag_anchor,
                last_click, frame, pending_frame, announced, completion_start,
                lsp_command, options, visible_frame, languages } =>

                // EVERY FIELD MUST BE LISTED, AND A MISSING ONE IS A MALFORMED
                // STATE RATHER THAN A COMPILE ERROR. The record literal below is
                // complete by construction, but a field the PATTERN omits can
                // never be restored -- and `selections`/`split`/`focus` were added
                // after this instance was written, which silently produced states
                // with no caret list: `selections_of` then answered a cursor for
                // an index past a five-element list, and the test driver looped.
                let one : EditorState :=
                    { docs := copy_list docs, active := active, mode := mode,
                        pending := copy_list pending, bindings := copy_list bindings,
                        status := status, selections := copy_sel_list selections,
                        split := copy_split split, focus := focus,
                        scroll := scroll, hscroll := hscroll, rows := rows, cols := cols,
                        registers := copy_list registers, picker_files := copy_list picker_files,
                        picker_dir := picker_dir, search_query := search_query,
                        search_forward := search_forward, attachments := copy_list attachments,
                        pending_jump := pending_jump,
                        drag_anchor := drag_anchor, last_click := last_click, frame := frame,
                        pending_frame := pending_frame, announced := copy_list announced,
                        completion_start := completion_start, lsp_command := lsp_command,
                        options := options, visible_frame := visible_frame, languages := languages } in

                let two : EditorState :=
                    { docs := copy_list docs, active := active, mode := mode,
                        pending := copy_list pending, bindings := copy_list bindings,
                        status := status, selections := copy_sel_list selections,
                        split := copy_split split, focus := focus,
                        scroll := scroll, hscroll := hscroll, rows := rows, cols := cols,
                        registers := copy_list registers, picker_files := copy_list picker_files,
                        picker_dir := picker_dir, search_query := search_query,
                        search_forward := search_forward, attachments := copy_list attachments,
                        pending_jump := pending_jump,
                        drag_anchor := drag_anchor, last_click := last_click, frame := frame,
                        pending_frame := pending_frame, announced := copy_list announced,
                        completion_start := completion_start, lsp_command := lsp_command,
                        options := options, visible_frame := visible_frame, languages := languages } in

                Pair.pair one two
        }
}

/// Field-wise copy of the per-buffer caret list -- `copy_list`'s twin, for a
/// list whose element is itself a value that must be restated to be duplicated.
#[terminating]
def copy_sel_list (sels : List Selections) : List Selections :=
    match sels {
        List.empty => List.empty,
        List.cons one rest => List.cons (copy_one_sel one) (copy_sel_list rest)
    }

/// One `Selections` restated -- the value the two copies share.
def copy_one_sel (sel : Selections) : Selections :=
    match sel {
        { ranges, primary } => { ranges := ranges, primary := primary }
    }

/// The pane tree's duplicate. `Option`-shaped because the field is.
///
/// A SHARED HANDLE RATHER THAN A DEEP COPY. `SplitTree` has no `Copy` instance:
/// a recursive instance over a recursive type is the shape that made the
/// checker diverge here (twelve minutes and no answer), and the affine rule does
/// not need one -- every place that reads a tree twice passes a `Shared` handle,
/// which is the cheaper and more honest answer for an immutable value.
///
/// THE TWO HALVES SHARE ONE TREE, and that is sound for the same reason: nothing
/// in the tree is mutable, so aliasing it cannot be observed. The alternative --
/// omitting the field -- produced states with NO caret list, which is what the
/// test driver's twelve-minute run eventually surfaced.
def copy_split (tree : Option SplitTree) : Option SplitTree :=
    match tree {
        Option.none => Option.none,
        Option.some t => Option.some t
    }

/// Field-wise list copy, so a duplicated state owns its own list cells.
#[terminating]
def copy_list {A : Type} (xs : List A) : List A :=
    match xs {
        List.empty => List.empty,
        List.cons one rest => List.cons one (copy_list rest)
    }

// ── the buffer browser's rows (Phase 2) ───────────────────────────────────
//
// ONE ROW PER OPEN BUFFER, as the browser lists them. The row is a NAME rather
// than a `Document`: the browser filters and reorders rows, and a `Document`
// carries a rope and a `History` (neither `Copy`, neither cheap), so holding the
// documents in the mode would make every keystroke in the filter duplicate the
// buffers. The INDEX is what an accept needs, and it is the one thing the name
// cannot give back.

/// One browser row: which buffer, what to call it, and whether it is dirty.
pub struct BufferEntry {
    index : I64,
    name : String,
    dirty : Bool
}

/// The buffer's index, read once.
pub def BufferEntry.index_of (e : BufferEntry) : I64 :=
    match e { { index, .. } => index }

/// The buffer's display name, read once.
pub def BufferEntry.name_of (e : BufferEntry) : String :=
    match e { { name, .. } => name }

/// Whether the buffer has unsaved changes, read once.
pub def BufferEntry.dirty_of (e : BufferEntry) : Bool :=
    match e { { dirty, .. } => dirty }

/// One row, built here so the record literal is never in argument position.
pub def BufferEntry.mk (index : I64) (name : String) (dirty : Bool) : BufferEntry :=
    { index := index, name := name, dirty := dirty }

/// A buffer's display name: its path, or `[scratch]` when it has none, with a
/// `[+]` marker when there are unsaved changes.
///
/// THE SAME THREE PIECES THE STATUS LINE USES (`view.mo`'s `ply_path` and
/// `ply_doc_dirty`), spelled here because the browser is a `model.mo` concern and
/// `view.mo` is the frame. A name that disagreed with the status line would make
/// the browser look like it was listing a different buffer.
///
/// A SCRATCH BUFFER HAS NO PATH, and `[scratch]` is what the status line calls it
/// -- so two scratch buffers read identically, which is honest: they ARE
/// indistinguishable except by position, and the position is the row's index.
pub def Document.buffer_name (doc : Document) : String :=
    // THE DOCUMENT IS READ TWICE (its path, its dirty flag). A bare alias
    // covers the two reads.
    let doc2 := doc in
    let label : String := buffer_path_label (Document.path_of doc2) in
    if Document.dirty doc2
    then String.concat label " [+]"
    else label

/// `[scratch]` for a pathless document, the path otherwise.
def buffer_path_label (path : Option String) : String :=
    match path {
        Option.none => "[scratch]",
        Option.some p => p
    }

/// Every open buffer as a browser row, in `docs` order -- which is the order the
/// browser lists and the order an accept's index names.
#[terminating]
pub def EditorState.buffer_entries (st : EditorState) : List BufferEntry :=
    buffer_entries_go (EditorState.docs_of st) 0

/// The row builder's walk.
#[terminating]
def buffer_entries_go (docs : List Document) (i : I64) : List BufferEntry :=
    match docs {
        List.empty => List.empty,
        List.cons one rest =>
            // The name and the dirty flag are two reads of one `Document`,
            // which is not `Copy`, so a BARE alias carries both
            // (`view-migration-state.md` rule 3).
            let d := one in
            let name : String := Document.buffer_name d in
            let dirty : Bool := Document.dirty d in
            List.cons (BufferEntry.mk i name dirty)
                (buffer_entries_go rest (i + 1))
    }

/// The state's `[options]` settings, read once.
/// The language registry, read once.
pub def EditorState.languages_of (st : EditorState) : Languages :=
    match st { { languages, .. } => languages }

/// The state with its registry replaced.
pub def EditorState.with_languages (st : EditorState) (l : Languages) : EditorState :=
    { st with languages := l }

/// The `LanguageSpec` for a language name, or `none` when no `languages.toml` row
/// claims it.
///
/// THE `none` CASE IS THE BUILT-IN PATH, not an error: `view.mo` falls back to
/// `Highlight.config_for`, which is the `monad`/`text` table pair this editor has
/// always had. So a configured language and an unconfigured one both paint.
pub def EditorState.spec_for_language (st : EditorState) (lang : String)
    : Option LanguageSpec :=
    Languages.spec_for (EditorState.languages_of st) lang

pub def EditorState.options_of (st : EditorState) : Options :=
    match st { { options, .. } => options }

/// The state with its options set -- what `main.mo`'s config pass calls once, after
/// merging the layers.
pub def EditorState.with_options (st : EditorState) (o : Options) : EditorState :=
    { st with options := o }

/// The byte offset recorded when the last completion request went out.
pub def EditorState.completion_start_of (st : EditorState) : I64 :=
    match st { { completion_start, .. } => completion_start }

/// The state with that offset set -- what `commands.mo`'s request path calls.
pub def EditorState.with_completion_start (st : EditorState) (n : I64) : EditorState :=
    { st with completion_start := n }

/// The `[lsp]` server command the config named, if any.
pub def EditorState.lsp_command_of (st : EditorState) : Option LspCommand :=
    match st { { lsp_command, .. } => lsp_command }

/// The state with its configured server command set -- `main.mo`'s config pass calls
/// this once, beside `with_options`.
pub def EditorState.with_lsp_command (st : EditorState) (c : Option LspCommand) : EditorState :=
    { st with lsp_command := c }
