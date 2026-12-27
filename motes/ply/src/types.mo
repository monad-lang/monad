// Ply's core value types -- declarations only.
//
// This file holds no function bodies on purpose. Expanding a `#[derive]`
// re-checks the whole derive-bearing file (plus its use-closure) in the
// Rust host's meta-capture path, and that path loses def-signature expected
// types: a file mixing derives with ordinary defs fails it on every struct
// literal and dot access (`cannot infer the type of { .. }`). Keeping the
// derives alone here is load-bearing. See `motes/tui/src/types.mo`, which
// records the same rule, and the `types.mo`/`rope.mo` split the plan calls
// for.
//
// Everything below is the plan's Design §1 verbatim, plus the one import
// the derive backend needs.

use std::map {BTreeMap}
// The derive backend. The compiler's unused-import analysis does not see
// macro-name dispatch as a reference, so this reads as unused -- it is not;
// removing it makes `#[derive BEq]` below fail with
// "macro `derive_beq` not found".
use std::derive {derive_beq}

/// A persistent rope over UTF-8 text. Every offset is a BYTE offset.
pub type Rope {
    leaf (text : String),
    node (left : Rope) (right : Rope) (bytes : I64) (newlines : I64) (depth : I64)
}

/// One selection: `anchor` is where it started, `head` is where the
/// cursor is. A bare cursor is `anchor == head`.
#[derive BEq]
pub struct Selection {
    anchor : I64,
    head : I64
}

/// Every selection in a view, plus which one is primary.
pub struct Selections {
    ranges : List Selection,
    primary : I64
}

/// One replacement: bytes `[start, stop)` of the OLD text become `text`.
#[derive BEq]
pub struct Change {
    start : I64,
    stop : I64,
    text : String
}

/// One node of the undo tree. `rope` is the full text AFTER `changes`.
pub struct Revision {
    parent : I64,
    rope : Rope,
    selections : Selections,
    changes : List Change,
    time_ms : I64
}

pub struct History {
    revisions : BTreeMap I64 Revision,
    current : I64,
    next_id : I64,
    saved : I64,
    /// How many revisions to KEEP in `revisions`; 0 means unbounded.
    ///
    /// `commands.mo`'s undo path stamps the live setting onto the history it
    /// rebuilds, so a `[history] max_revisions` in `config.toml` reaches the prune
    /// without `history.mo` importing the config (a module cycle -- the same reason
    /// `config.mo` cannot import the command registry).
    ///
    /// IT LIVES ON THE HISTORY RATHER THAN BEING A `commit` PARAMETER because every
    /// `commit` caller would otherwise have to thread a number it does not own, and
    /// the one that forgot would be the one that leaked.
    max_revisions : I64
}

#[derive BEq]
pub type Mode {
    normal,
    insert,
    select,
    /// `:` command line. The payload is the text typed so far -- and it is
    /// the WHOLE truth about the line, so leaving the mode throws it away
    /// with no cleanup pass (`EditorState.cmd_line_of` reads it).
    command (line : String),
    /// `/` search. The payload is the QUERY typed so far, by exactly the
    /// rule `command` follows. The COMMITTED query (what `n`/`N` repeat) is
    /// NOT here: it lives on the state, because it outlives the mode -- you
    /// leave search mode and `n` still repeats the last search.
    search (query : String),
    /// The `Space f` file picker. The payload is the FILTER typed so far
    /// plus the highlighted row. The candidate LIST is deliberately NOT
    /// here: it arrives from `IO.list_dir` as a message
    /// (`EditorMsg.picker_files`) and lives on the state, because a mode is
    /// a value the update rebuilds per keystroke and a few thousand path
    /// strings do not belong in one. The scroll OFFSET is not here either --
    /// the view derives it from `selected` and the window height, the way
    /// `View.first_visible` derives the text area's.
    picker (query : String) (selected : I64),
    /// `K`'s answer, shown as a box over the buffer. The payload is the tui
    /// DIALOG holding the answer, already decoded.
    ///
    /// A MODE RATHER THAN A STATUS-LINE STRING, and that is the whole point:
    /// a hover's answer is often several lines (a signature plus a doc
    /// comment), and a status line is one row. The mode also gives the answer
    /// a way to be DISMISSED and a place to be drawn that is not competing with
    /// the report of the last command.
    ///
    /// THE PAYLOAD IS THE ANSWER PLUS ITS SCROLL OFFSET, and the second half
    /// is what lets the box be `tui`'s dialog without the payload being one.
    /// `view.mo` builds a `DialogModel` from these two on every frame and lays
    /// it out with `Dialog.rows` -- so the sizing, centering, wrapping and
    /// window arithmetic are the component's -- while the MODE stays two `Copy`
    /// values.
    ///
    /// A `DialogModel` IN THE MODE WOULD BE A USE-AFTER-FREE. `Mode` has a
    /// `Copy` instance (and `EditorState`'s depends on it), and duplicating a
    /// `DialogModel` copies its `InputState` field twice -- two handles into one
    /// buffer. Doing exactly that crashed the test driver with a segfault before
    /// this comment was written. The scroll offset is the part the box needs to
    /// remember between keystrokes, and it is an `I64`.
    hover (text : String) (scroll : I64),
    /// A YES/NO QUESTION over the buffer, with the dialog's highlighted option.
    ///
    /// THE PAYLOAD IS THE HIGHLIGHT AND NOTHING ELSE, by the same rule
    /// `hover`'s follows: the title, the body and the options are built from a
    /// `ConfirmKind` on every step (`commands.mo`'s `confirm_dialog`), so a
    /// question that gains a third option gains it in one place and the mode
    /// stays one `Copy` scalar.
    ///
    /// `confirm_quit` is the ONLY question today (`Space q` on a dirty buffer);
    /// the variant carries WHICH question rather than the text of one, because
    /// Enter's answer is a command, and a command is chosen by kind.
    confirm (kind : ConfirmKind) (selected : I64),
    /// THE KEY GUIDE: what `Space` (and `g`, `m`, `Ctrl-w`) can be followed by.
    ///
    /// IT OPENS ON IDLE, NOT ON THE KEY ITSELF, because `Space` is already a
    /// PREFIX for `Space f`/`w`/`q`/`Q`. Binding `Space` outright would shadow
    /// every one of them -- `Keymap.resolve` answers `matched` before `prefix`,
    /// so an exact row for `Space` wins over the chords below it and `Space w`
    /// would stop writing. So the chord stays a prefix and the guide appears
    /// once the prefix has sat idle for a frame: a user typing `Space w` at
    /// speed fires `write` inside one batch and never sees it.
    ///
    /// THE PAYLOAD IS PLAIN `Copy` SCALARS for `hover`'s reason: `from` is the
    /// PREFIX being explained (`"Space"`), and the rows are rebuilt from the
    /// binding table every frame (`dialogs.mo`'s `key_guide_dialog`), so a
    /// rebind in `config.toml` shows up in the guide with no state to update.
    /// `selected` is the highlighted row and `scroll` the box's offset.
    help (from : String) (selected : I64) (scroll : I64),
    /// THE BUFFER BROWSER (`Space b`): every open buffer, filtered by what has
    /// been typed, with one row highlighted.
    ///
    /// THE PAYLOAD IS THE FILTER AND THE HIGHLIGHT, the shape `picker` uses and for
    /// the same reason: the ROWS are rebuilt from `EditorState.docs` on every frame
    /// (`model.mo`'s `buffer_entries`), because a buffer list copied into the mode
    /// would be a second truth about which buffers are open -- and the copy would go
    /// stale the moment an `:e` added one.
    ///
    /// THERE IS NO PATH OR OFFSET IN THE HIGHLIGHT. `picker` resolves its highlight
    /// to a candidate by RANKING the list; the browser's accept needs the same
    /// round trip, and it gets it from `Browser.rank` rather than a stashed index,
    /// so a filter typed between two keystrokes cannot leave the highlight pointing
    /// at a row that has moved.
    browser (query : String) (selected : I64),
    /// THE COMPLETION BOX: what the server offered at the caret.
    ///
    /// `prefix_start` IS THE BYTE OFFSET THE TYPED WORD BEGAN AT, and it is the whole
    /// reason this mode exists rather than reusing `browser`'s shape: accepting an
    /// item REPLACES the bytes from `prefix_start` to the caret, not just inserts. The

    /// server's answer describes the word being typed, so the word has to be known --
    /// and re-deriving it at accept time would read a buffer the user may have moved
    /// in since.
    ///
    /// `selected` IS AN INDEX INTO THE ROWS, which are the session's completions. The
    /// list itself is NOT here: it belongs to the session (one answer, replaced
    /// wholesale per request), and a copy in the mode would be a second truth about
    /// what the server said.
    complete (prefix_start : I64) (selected : I64)
}

/// Which question a `Mode.confirm` is asking. Its own type so the mode stays
/// comparable and `Copy`, and so a second question is a constructor rather than
/// a string comparison.
#[derive BEq]
pub type ConfirmKind {
    /// `Space q` with unsaved changes: the buffer would be lost.
    quit
}

// ── the pane tree (Phase 8) ────────────────────────────────────────────────
//
// IT LIVES HERE, NOT IN `pane.mo`, for one reason: `EditorState` holds an
// `Option SplitTree`, `model.mo` imports this module, and a type declared in
// `pane.mo` would need `pane.mo` to import `model.mo` back. The OPERATIONS over
// the tree stay in `pane.mo`; only the shape is here, beside `Mode`.

/// One view of one buffer: which buffer, from where, and at what offset.
///
/// A PANE IS A VIEW, NOT A BUFFER. The rope, the history and the version belong
/// to `EditorState.docs` and are shared by every pane showing that buffer -- so
/// two panes on one file show one text with two carets, which is Phase 8's whole
/// point.
pub struct Pane {
    /// Which buffer, as an index into `EditorState.docs`.
    doc : I64,
    /// This view's caret. Its own even when another pane shows the same buffer.
    selections : Selections,
    /// The first visible line of THIS view.
    scroll : I64,
    /// The first visible column of THIS view.
    hscroll : I64
}

/// How the text area is divided.
///
/// A TREE RATHER THAN A PAIR: two panes is what a pair of fields expresses, but
/// three side by side with one of them stacked is not. The constructors say how
/// the CHILDREN sit (`vsplit` puts them left and right), not how the divider is
/// drawn -- the confusion is a standing one in every editor's `:sp`/`:vsp`.
pub type SplitTree {
    /// One view of one buffer.
    leaf (pane : Pane),
    /// Side by side: `l` left, `r` right.
    vsplit (l : SplitTree) (r : SplitTree),
    /// Stacked: `l` above, `r` below.
    hsplit (l : SplitTree) (r : SplitTree)
}
