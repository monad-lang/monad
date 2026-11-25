/// The LSP buffer lifecycle: what the server is told, and when.
///
/// THE GATE THAT MATTERS IS `test_a_second_buffer_is_announced_once`. Before the
/// lifecycle work only the buffer the editor STARTED on was announced, so `:e`,
/// a picker accept and `:bn` all added buffers the server had never heard of --
/// `gd`, hover and diagnostics then did nothing in them, silently. Everything
/// else here pins the two rules that keep the fix honest: announce only what the
/// server does not already know, and stop believing a URI is known once the buffer
/// is closed.
///
/// THE PURE HALF ONLY. `lsp_lifecycle_msg` answers the message the fold dispatches
/// and `did_close_cmd` answers the command the close issues; both are readable
/// without a process, which is what lets these tests run in the ordinary sweep.
/// The live server is `lsp_transport_tests.mo`'s job.
use init::shared {Shared}
use lib::model {Document, Document.of_text, Document.of_file, EditorState,
    EditorState.init, EditorState.with_doc_added, EditorState.with_active,
    EditorState.active_of, EditorState.with_announced, EditorState.announced_of,
    EditorState.forget_announced, EditorState.without_doc, EditorState.active_doc,
    EditorState.with_active_doc, EditorState.doc_count, EditorState.status_of,
    Document.history_of, EditorMsg}
use lib::commands {cmd_buffer_close, lsp_lifecycle_msg, pane_tree_or_single}
use lib::pane {panes_of, tree_without_doc, pane_doc}
use lib::types {Pane, SplitTree, History}
use lib::selection {Selections.cursor}

// ── fixtures ─────────────────────────────────────────────────────────────

/// A ready state over one named buffer.
def lc_state (path : String) : EditorState :=
    EditorState.init (Document.of_file path "one\ntwo\n") 24 80

/// A state over two named buffers, focused on the second.
def lc_two (first : String) (second : String) : EditorState :=
    let started : EditorState := lc_state first in
    let grown : EditorState :=
        EditorState.with_doc_added started (Document.of_file second "three\n") in
    EditorState.with_active grown 1

/// The URI inside a lifecycle message, or `""` when there is none.
def lc_msg_uri (m : Option EditorMsg) : String :=
    match m {
        Option.none => "",
        Option.some msg =>
            match msg {
                EditorMsg.did_open uri _ _ => uri,
                _ => ""
            }
    }

/// The message's language, or `""`.
def lc_msg_language (m : Option EditorMsg) : String :=
    match m {
        Option.none => "",
        Option.some msg =>
            match msg {
                EditorMsg.did_open _ language _ => language,
                _ => ""
            }
    }

/// Whether a lifecycle answer is still owed.
def lc_owes (m : Option EditorMsg) : Bool :=
    match m {
        Option.none => false,
        Option.some _ => true
    }

// ── the gate ────────────────────────────────────────────────────────────

/// A SECOND BUFFER IS ANNOUNCED -- the bug this whole item exists for. The started
/// buffer is already announced by the attach path (recorded here the way
/// `main.mo` records it), and focusing the second one owes its own `didOpen`.
#[test]
def test_a_second_buffer_is_announced_once : Bool :=
    let started : EditorState := lc_state "a.mo" in
    let told : EditorState := EditorState.with_announced started "file://a.mo" in
    let grown : EditorState :=
        EditorState.with_doc_added told (Document.of_file "b.mo" "x\n") in
    let focused : EditorState := EditorState.with_active grown 1 in
    String.beq (lc_msg_uri (lsp_lifecycle_msg focused)) "file://b.mo"

/// AND ONLY ONCE: a buffer the server already knows owes nothing, so focusing it
/// again does not re-open a document the server holds (which it would reject).
#[test]
def test_a_known_buffer_owes_nothing : Bool :=
    let started : EditorState := lc_state "a.mo" in
    let told : EditorState := EditorState.with_announced started "file://a.mo" in
    Bool.not (lc_owes (lsp_lifecycle_msg told))

/// The language travels with the announcement, because `didOpen` is where a
/// server learns which grammar to use -- a default would leave every buffer
/// highlighted as plain text server-side.
#[test]
def test_the_announcement_carries_the_language : Bool :=
    String.beq (lc_msg_language (lsp_lifecycle_msg (lc_state "x.mo"))) "monad"

/// A SCRATCH BUFFER IS NOT ANNOUNCED: it has no URI a server could key on, and
/// inventing one would make the server's answers name a file that does not exist.
#[test]
def test_a_scratch_buffer_is_not_announced : Bool :=
    let bare : EditorState := EditorState.init (Document.of_text "scratch\n") 24 80 in
    Bool.not (lc_owes (lsp_lifecycle_msg bare))

/// The set is IDEMPOTENT: recording the same URI twice leaves one entry, so a
/// buffer focused, left and focused again never queues a second announcement.
#[test]
def test_recording_a_uri_twice_keeps_one : Bool :=
    let once : EditorState := EditorState.with_announced (lc_state "a.mo") "file://a.mo" in
    let twice : EditorState := EditorState.with_announced once "file://a.mo" in
    I64.beq (List.length (EditorState.announced_of twice)) 1

// ── closing a buffer (`:bd`) ────────────────────────────────────────────

/// CLOSING A BUFFER REMOVES IT, and the active index follows: two buffers, focus
/// the second, close it -- one buffer left and the editor is on it.
#[test]
def test_closing_the_last_buffer_shrinks_the_list : Bool :=
    let st : EditorState := lc_two "a.mo" "b.mo" in
    match EditorState.without_doc st 1 {
        Option.none => false,
        Option.some fewer =>
            let sh : Shared EditorState := Shared.of fewer in
            Bool.and (I64.beq (EditorState.doc_count (Shared.get sh)) 1)
                (I64.beq (EditorState.active_of (Shared.get sh)) 0)
    }

/// THE LAST BUFFER CANNOT BE CLOSED -- there would be nowhere to draw.
#[test]
def test_the_last_buffer_cannot_be_closed : Bool :=
    match EditorState.without_doc (lc_state "a.mo") 0 {
        Option.none => true,
        Option.some _ => false
    }

/// CLOSING BEFORE THE ACTIVE BUFFER MOVES THE FOCUS WITH IT: two buffers on the
/// second, close the FIRST -- the buffer you were reading is still the focused one.
#[test]
def test_closing_before_the_focus_keeps_the_buffer : Bool :=
    let st : EditorState := lc_two "a.mo" "b.mo" in
    match EditorState.without_doc st 0 {
        Option.none => false,
        Option.some fewer => I64.beq (EditorState.active_of fewer) 0
    }

/// A CLOSE FORGETS THE ANNOUNCEMENT, so re-opening the file announces it again
/// rather than believing the server still holds a document that was closed.
#[test]
def test_a_close_forgets_the_announcement : Bool :=
    let told : EditorState := EditorState.with_announced (lc_state "a.mo") "file://a.mo" in
    let forgotten : EditorState := EditorState.forget_announced told "file://a.mo" in
    I64.beq (List.length (EditorState.announced_of forgotten)) 0

/// `:bd` REFUSES A DIRTY BUFFER, and the refusal names the way out. Losing text
/// silently is the one thing this editor must never do.
#[test]
def test_bd_refuses_a_dirty_buffer : Bool :=
    let st : EditorState := lc_dirty (lc_state "a.mo") in
    match cmd_buffer_close st {
        Pair.pair after _cmd =>
            let sh : Shared EditorState := Shared.of after in
            Bool.and (I64.beq (EditorState.doc_count (Shared.get sh)) 1)
                (String.starts_with "unsaved changes" (EditorState.status_of (Shared.get sh)))
    }

/// A CLEAN `:bd` REPORTS THAT IT CLOSED, so the key visibly did something.
#[test]
def test_bd_reports_a_close : Bool :=
    let st : EditorState := lc_two "a.mo" "b.mo" in
    match cmd_buffer_close st {
        Pair.pair after _cmd =>
            let sh : Shared EditorState := Shared.of after in
            Bool.and (I64.beq (EditorState.doc_count (Shared.get sh)) 1)
                (String.beq (EditorState.status_of (Shared.get sh)) "buffer closed")
    }

/// A state with unsaved changes. The history's `saved` is moved off `current`
/// with a record update -- that inequality IS what `Document.dirty` reads, so the
/// test does not need a real edit to make a buffer dirty.
def lc_dirty (st : EditorState) : EditorState :=
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc =>
            let sh : Shared Document := Shared.of doc in
            let edited : Document :=
                Document.with_history (Shared.get sh)
                    (lc_unsaved (Document.history_of (Shared.get sh))) in
            EditorState.with_active_doc st edited
    }

/// `h` with `saved` one revision behind `current`.
def lc_unsaved (h : History) : History :=
    let sh : Shared History := Shared.of h in
    ply_saved_behind (Shared.get sh)

// ── panes after a close ─────────────────────────────────────────────────

/// CLOSING A BUFFER RE-SHAPES THE PANES. A pane names its buffer by INDEX, so a
/// close that left the tree alone would point a pane at whatever slid into the
/// slot -- showing the user a file they never asked for.
#[test]
def test_a_closed_buffer_leaves_the_pane_tree : Bool :=
    let tree : SplitTree := lc_tree_two_docs in
    match tree_without_doc tree 1 {
        Option.none => false,
        Option.some fewer => I64.beq (List.length (panes_of fewer)) 1
    }

/// AND THE SURVIVORS SHIFT DOWN: with panes on buffers 0, 1 and 2, closing buffer
/// 0 leaves panes naming 0 and 1 -- never a pane still naming 2.
#[test]
def test_survivors_shift_down : Bool :=
    match tree_without_doc lc_tree_three_docs 0 {
        Option.none => false,
        Option.some fewer => lc_docs_are fewer [0, 1]
    }

/// Every pane showing the closed buffer means NO pane survives, which the caller
/// answers by collapsing to the plain editor rather than by drawing nothing.
#[test]
def test_a_tree_of_one_buffer_closes_completely : Bool :=
    let tree : SplitTree := pane_tree_or_single (lc_state "a.mo") in
    match tree_without_doc tree 0 {
        Option.none => true,
        Option.some _ => false
    }

/// Three panes over three buffers: 0, 1, 2.
def lc_tree_three_docs : SplitTree :=
    let p0 : Pane := lc_pane 0 in
    let p1 : Pane := lc_pane 1 in
    let p2 : Pane := lc_pane 2 in
    SplitTree.vsplit (SplitTree.vsplit (SplitTree.leaf p0) (SplitTree.leaf p1))
        (SplitTree.leaf p2)

/// Two panes: buffer 0 on the left, buffer 1 on the right.
def lc_tree_two_docs : SplitTree :=
    let p0 : Pane := lc_pane 0 in
    let p1 : Pane := lc_pane 1 in
    SplitTree.vsplit (SplitTree.leaf p0) (SplitTree.leaf p1)

/// A pane looking at buffer `doc` with a caret at 0.
def lc_pane (doc : I64) : Pane :=
    { doc := doc, selections := Selections.cursor 0, scroll := 0, hscroll := 0 }

/// The history with `saved` one behind `current`: the record is read ONCE here,
/// in its own def, because a `{ h with ... }` update and a field read in one body
/// are two uses of one non-`Copy` binder.
def ply_saved_behind (h : History) : History :=
    match h {
        { current, revisions, next_id, .. } =>
            { revisions := revisions, current := current, next_id := next_id,
                saved := current - 1 }
    }

/// The tree's buffer indices, in screen order, are exactly `want`. Compared
/// element-wise by hand: `std::list` has no element-wise `beq` for `I64` (only
/// `List.any` and friends), and inventing an instance for a test would be a
/// broader change than this file's question.
def lc_docs_are (tree : SplitTree) (want : List I64) : Bool :=
    lc_same_ints (lc_docs_of tree) want

/// Two `I64` lists hold the same numbers in the same order.
#[terminating]
def lc_same_ints (got : List I64) (want : List I64) : Bool :=
    match got {
        List.empty =>
            match want {
                List.empty => true,
                List.cons _ _ => false
            },
        List.cons one rest =>
            match want {
                List.empty => false,
                List.cons w wrest => Bool.and (I64.beq one w) (lc_same_ints rest wrest)
            }
    }

/// The buffer indices a tree's panes name, in screen order.
#[terminating]
def lc_docs_of (tree : SplitTree) : List I64 :=
    lc_docs_list (panes_of tree)

/// `panes_of` as buffer indices.
#[terminating]
def lc_docs_list (ps : List Pane) : List I64 :=
    match ps {
        List.empty => List.empty,
        List.cons one rest => List.cons (pane_doc one) (lc_docs_list rest)
    }
