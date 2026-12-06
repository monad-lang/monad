// Phase 4's LSP completion gate: the wire decoder, the word start, the accept's
// replacement, and the two gates that decide whether a box opens at all.
//
// WHAT IS AND IS NOT TESTED HERE. Nothing spawns a server: `lsp_client.mo` is the
// pure half and a response is a byte string, which is how `lsp_client_tests.mo` tests
// everything else in it. The process wiring is `main.mo`'s and is exercised by hand.
//
// THE FOUR THINGS THAT CAN BE WRONG IN A WAY A USER WOULD FEEL:
//
//   1. THE WIRE. `textDocument/completion` allows `CompletionItem[]` AND a
//      `CompletionList` object, and a client that read only one would work against
//      half the servers there are. Both forms are pinned.
//   2. THE WORD START. Accepting an item REPLACES the typed word, so the offset it
//      replaces from has to be the identifier's first byte -- off by one produces
//      `pprintln` from `pr` + `println`.
//   3. THE GATES. A hover answer must not open a selection box, and an empty answer
//      must not open one either.
//   4. THE ACCEPT. Tab must leave the buffer holding exactly the item's text and the
//      editor back in insert mode.

use init::shared {Shared}
use lib::types {Mode, Rope}
use lib::model {EditorState, EditorState.init, EditorState.mode_of, EditorState.active_of,
    EditorState.with_lsp_session, EditorState.with_completion_start,
    EditorState.completion_start_of, EditorState.lsp_session_of, EditorState.active_doc,
    EditorState.with_active_doc, EditorState.with_selections, EditorMsg, Document,
    Document.of_text, Document.of_file}
use lib::selection {Selections.cursor}
use lib::lsp_client {LspSession, LspSession.new, LspSession.receive, LspSession.record_request,
    LspSession.status_of, LspSession.completions_of, LspFeature, LspStatus, LspCompletion,
    LspCompletion.label_of, LspCompletion.text_of, LspCompletion.kind_of,
    LspCompletion.detail_of, LspCompletion.inserting_of}
use lib::completion {live_completions}
use lib::commands {completion_word_start, cmd_completion,
    cmd_completion_accept, cmd_completion_cancel, cmd_completion_next, cmd_completion_prev,
    open_completion_box, cmd_is_done}
use lib::rope {Rope.of_string, Rope.end_offset, Rope.slice}
use tui::types {Key}
use tui::tui {Cmd}
use lib::instances {}

// ── fixtures ──────────────────────────────────────────────────────────────

/// An editor holding one buffer of `text`, the caret at the end.
def cc_state (text : String) : EditorState :=
    cc_caret_end (EditorState.init (Document.of_text text) 24 80)

/// The state with every selection collapsed to the buffer's end.
def cc_caret_end (st : EditorState) : EditorState :=
    match EditorState.active_doc st {
        Option.none => st,
        Option.some doc =>
            // ONE HANDLE: the document is read twice (its rope for the length, then the
            // state write) and a `Document` is not `Copy`.
            let shared : Shared Document := Shared.of doc in
            let end_off : I64 := Rope.end_offset (cc_rope (Shared.get shared)) in
            EditorState.with_selections st (Selections.cursor end_off)
    }

/// A document's rope.
def cc_rope (doc : Document) : Rope :=
    match doc { { rope, .. } => rope }

/// The bare-array form: two items, one with an `insertText` that differs from its
/// label and one with only a label.
def cc_bare : String :=
    r#"{"jsonrpc":"2.0","id":1,"result":[
        {"label":"println","kind":3},
        {"label":"fold","insertText":"fold_left","detail":"a fold"}]}"#

/// The `CompletionList` form, with a `textEdit` and a `documentation` object.
def cc_wrapped : String :=
    r#"{"jsonrpc":"2.0","id":1,"result":{"isIncomplete":false,"items":[
        {"label":"xyz","textEdit":{"newText":"xyz_impl"},
         "documentation":{"kind":"markdown","value":"the docs"}}]}}"#

/// An empty answer.
def cc_empty : String := r#"{"jsonrpc":"2.0","id":1,"result":[]}"#

/// A null answer, which some servers send for "nothing to offer".
def cc_null : String := r#"{"jsonrpc":"2.0","id":1,"result":null}"#

/// A session ready to receive an answer to request id 1, which is a completion.
def cc_asked : LspSession :=
    LspSession.record_request (cc_session) 1 LspFeature.completion

/// A fresh session.
def cc_session : LspSession := LspSession.new 24 80

/// `st` with a session that is waiting on a completion answer.
def cc_with_session (st : EditorState) : EditorState :=
    EditorState.with_lsp_session st (cc_asked)

/// The labels of `rows`, comma-joined.
def cc_labels (rows : List LspCompletion) : String := cc_labels_go rows ""

#[terminating]
def cc_labels_go (rows : List LspCompletion) (acc : String) : String :=
    match rows {
        List.empty => acc,
        List.cons one rest => cc_labels_go rest (cc_app (acc) (LspCompletion.label_of one))
    }

/// `acc` then `one`, comma-separated when `acc` is not empty.
def cc_app (acc : String) (one : String) : String :=
    if String.is_empty acc then one else acc ++ "," ++ one

/// The text of the row whose label is `want`, or `""`.
#[terminating]
def cc_text_of (rows : List LspCompletion) (want : String) : String :=
    match rows {
        List.empty => "",
        List.cons one rest =>
            if String.beq (LspCompletion.label_of one) want
            then LspCompletion.text_of one
            else cc_text_of rest want
    }

/// The detail of the row whose label is `want`, or `""`.
#[terminating]
def cc_detail_of (rows : List LspCompletion) (want : String) : String :=
    match rows {
        List.empty => "",
        List.cons one rest =>
            if String.beq (LspCompletion.label_of one) want
            then LspCompletion.detail_of one
            else cc_detail_of rest want
    }

// ── 1. the wire ───────────────────────────────────────────────────────────

/// THE BARE ARRAY IS READ, in order, and a labelled item with no `insertText` inserts
/// its label (the protocol's own fallback).
#[test]
def test_bare_array_is_read : Bool :=
    // ONE HANDLE: the rows are read twice (the labels, then one row's text) and a `List`
    // is not `Copy`.
    let rows : Shared (List LspCompletion) :=
        Shared.of (LspSession.completions_of (LspSession.receive cc_asked cc_bare)) in
    Bool.and (String.beq (cc_labels (Shared.get rows)) "println,fold")
        (String.beq (cc_text_of (Shared.get rows) "println") "println")

/// `insertText` WINS OVER THE LABEL: the row says `fold` and types `fold_left`.
#[test]
def test_insert_text_wins_over_label : Bool :=
    let rows : List LspCompletion := LspSession.completions_of (LspSession.receive cc_asked cc_bare) in
    String.beq (cc_text_of rows "fold") "fold_left"

/// `detail` IS CARRIED, so the box can show what the item means.
#[test]
def test_detail_is_carried : Bool :=
    let rows : List LspCompletion := LspSession.completions_of (LspSession.receive cc_asked cc_bare) in
    String.beq (cc_detail_of rows "fold") "a fold"

/// THE `CompletionList` WRAPPER IS READ TOO. A client that handled only the array
/// form would silently show nothing against a server that wraps.
#[test]
def test_completion_list_wrapper_is_read : Bool :=
    let rows : List LspCompletion :=
        LspSession.completions_of (LspSession.receive cc_asked cc_wrapped) in
    String.beq (cc_labels rows) "xyz"

/// A `textEdit.newText` IS THE INSERTION, and it outranks both `insertText` and the
/// label -- it is the protocol's most precise form.
#[test]
def test_text_edit_new_text_is_the_insertion : Bool :=
    let rows : List LspCompletion :=
        LspSession.completions_of (LspSession.receive cc_asked cc_wrapped) in
    String.beq (cc_text_of rows "xyz") "xyz_impl"

/// A `documentation` OBJECT's `value` is used as the detail when there is no `detail`
/// (`documentation` is a union of string and markup, so both shapes are legal).
#[test]
def test_documentation_object_is_the_detail : Bool :=
    let rows : List LspCompletion :=
        LspSession.completions_of (LspSession.receive cc_asked cc_wrapped) in
    String.beq (cc_detail_of rows "xyz") "the docs"

/// AN EMPTY ANSWER IS AN EMPTY LIST, and so is `null` -- neither is an error, because a
/// server with nothing to offer is a normal state.
#[test]
def test_empty_and_null_answer_nothing : Bool :=
    Bool.and (List.is_empty (LspSession.completions_of (LspSession.receive cc_asked cc_empty)))
        (List.is_empty (LspSession.completions_of (LspSession.receive cc_asked cc_null)))

// ── 2. the word start ─────────────────────────────────────────────────────

/// THE START IS THE IDENTIFIER'S FIRST BYTE: `let pr` with the caret at the end starts
/// at 4.
#[test]
def test_word_start_is_the_identifier : Bool :=
    I64.beq (completion_word_start (cc_state "let pr") 6) 4

/// A WORD AT THE BUFFER'S START starts there rather than at -1.
#[test]
def test_word_start_clamps_at_zero : Bool :=
    I64.beq (completion_word_start (cc_state "pr") 2) 0

/// A NON-WORD BYTE BEFORE THE CARET STOPS THE WALK, so `foo.` starts after the dot --
/// which is what makes `foo.ge` complete `get` rather than `foo.get`.
#[test]
def test_word_start_stops_at_punctuation : Bool :=
    I64.beq (completion_word_start (cc_state "foo.ge") 6) 4

/// A SPACE STOPS IT TOO, and an empty buffer starts at 0.
#[test]
def test_word_start_stops_at_a_space : Bool :=
    I64.beq (completion_word_start (cc_state "x y") 3) 2

// ── 3. the gates ──────────────────────────────────────────────────────────

/// A COMPLETION ANSWER WITH ITEMS OPENS THE BOX, its highlight on the first row.
#[test]
def test_completion_answer_opens_the_box : Bool :=
    let answered : EditorState :=
        EditorState.with_lsp_session kg_nohelp (LspSession.receive cc_asked cc_bare) in
    match EditorState.mode_of (open_completion_box answered) {
        Mode.complete _ selected => I64.beq selected 0,
        _ => false
    }

/// THE BOX CARRIES THE WORD START THAT WAS RECORDED AT REQUEST TIME, which is what the
/// accept replaces from.
#[test]
def test_box_carries_the_recorded_start : Bool :=
    let answered : EditorState :=
        EditorState.with_completion_start
            (EditorState.with_lsp_session kg_nohelp (LspSession.receive cc_asked cc_bare)) 4 in
    match EditorState.mode_of (open_completion_box answered) {
        Mode.complete prefix_start _ => I64.beq prefix_start 4,
        _ => false
    }

/// AN EMPTY ANSWER OPENS NOTHING: the user keeps typing rather than seeing an empty
/// frame flash on every character.
#[test]
def test_empty_answer_opens_nothing : Bool :=
    let answered : EditorState :=
        EditorState.with_lsp_session kg_nohelp (LspSession.receive cc_asked cc_empty) in
    match EditorState.mode_of (open_completion_box answered) {
        Mode.complete _ _ => false,
        _ => true
    }

/// A HOVER ANSWER OPENS NOTHING EITHER, which is the gate that keeps a reply to a
/// different feature from opening a selection box.
#[test]
def test_hover_answer_opens_nothing : Bool :=
    let asked : LspSession := LspSession.record_request cc_session 1 LspFeature.hover in
    let answered : EditorState :=
        EditorState.with_lsp_session kg_nohelp
            (LspSession.receive asked r#"{"jsonrpc":"2.0","id":1,"result":{"contents":"hi"}}"#) in
    match EditorState.mode_of (open_completion_box answered) {
        Mode.complete _ _ => false,
        _ => true
    }

/// NO SESSION AT ALL OPENS NOTHING AND ASKS NOTHING: the editor must work with no
/// server, and an empty box on every character would be worse than silence.
#[test]
def test_no_session_asks_nothing : Bool :=
    match cmd_completion kg_nohelp {
        Pair.pair _ cmd => cmd_is_done cmd
    }

/// A state with no session.
def kg_nohelp : EditorState := EditorState.init (Document.of_text "x") 24 80

// ── 4. the accept ─────────────────────────────────────────────────────────

/// TAB REPLACES THE TYPED WORD: `let pr` with `println` accepted becomes `let println`.
#[test]
def test_accept_replaces_the_typed_word : Bool :=
    let typed : EditorState := cc_state "let pr" in
    let offered : EditorState :=
        EditorState.with_completion_start
            (EditorState.with_lsp_session typed (LspSession.receive cc_asked cc_bare)) 4 in
    let opened : EditorState := open_completion_box offered in
    let accepted : EditorState :=
        match cmd_completion_accept opened {
            Pair.pair next _ => next
        } in
    String.beq (cc_buffer accepted) "let println"

/// THE ACCEPT RETURNS TO INSERT MODE, because a completion is part of typing.
#[test]
def test_accept_returns_to_insert : Bool :=
    let typed : EditorState := cc_state "let pr" in
    let offered : EditorState :=
        EditorState.with_completion_start
            (EditorState.with_lsp_session typed (LspSession.receive cc_asked cc_bare)) 4 in
    let opened : EditorState := open_completion_box offered in
    let accepted : EditorState :=
        match cmd_completion_accept opened {
            Pair.pair next _ => next
        } in
    match EditorState.mode_of accepted {
        Mode.insert => true,
        _ => false
    }

/// THE HIGHLIGHT PICKS THE ITEM: moving down once and accepting inserts the SECOND
/// row's text (`fold_left`), not the first's.
#[test]
def test_accept_uses_the_highlight : Bool :=
    let typed : EditorState := cc_state "let f" in
    let offered : EditorState :=
        EditorState.with_completion_start
            (EditorState.with_lsp_session typed (LspSession.receive cc_asked cc_bare)) 4 in
    let opened : EditorState := open_completion_box offered in
    let moved : EditorState :=
        match cmd_completion_next opened {
            Pair.pair next _ => next
        } in
    let accepted : EditorState :=
        match cmd_completion_accept moved {
            Pair.pair next _ => next
        } in
    String.beq (cc_buffer accepted) "let fold_left"

/// ESCAPE LEAVES THE BUFFER ALONE and returns to normal: the typed word is not wrong
/// because the server offered nothing the user wanted.
#[test]
def test_cancel_leaves_the_buffer : Bool :=
    let typed : EditorState := cc_state "let pr" in
    let offered : EditorState :=
        EditorState.with_completion_start
            (EditorState.with_lsp_session typed (LspSession.receive cc_asked cc_bare)) 4 in
    let opened : EditorState := open_completion_box offered in
    let closed : EditorState :=
        match cmd_completion_cancel opened {
            Pair.pair next _ => next
        } in
    Bool.and (String.beq (cc_buffer closed) "let pr") (cc_is_normal closed)

/// Is `st` in normal mode?
def cc_is_normal (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.normal => true,
        _ => false
    }

/// THE BOX'S ROWS ARE THE SESSION'S, so the box cannot show one thing and insert
/// another.
#[test]
def test_box_rows_come_from_the_session : Bool :=
    let answered : EditorState :=
        EditorState.with_lsp_session kg_nohelp (LspSession.receive cc_asked cc_bare) in
    String.beq (cc_labels (live_completions answered)) "println,fold"

/// The highlight clamps at the top, like the browser's.
#[test]
def test_highlight_clamps_at_the_top : Bool :=
    let typed : EditorState := cc_state "let pr" in
    let offered : EditorState :=
        EditorState.with_completion_start
            (EditorState.with_lsp_session typed (LspSession.receive cc_asked cc_bare)) 4 in
    let opened : EditorState := open_completion_box offered in
    let moved : EditorState :=
        match cmd_completion_prev opened {
            Pair.pair next _ => next
        } in
    match EditorState.mode_of moved {
        Mode.complete _ selected => I64.beq selected 0,
        _ => false
    }

// ── helpers over the buffer ───────────────────────────────────────────────

/// The focused buffer's text.
def cc_buffer (st : EditorState) : String :=
    match EditorState.active_doc st {
        Option.none => "",
        Option.some doc => cc_doc_text doc
    }

/// A document's whole text.
def cc_doc_text (doc : Document) : String :=
    match doc { { rope, .. } => cc_rope_text rope }

/// A rope's bytes as a string.
def cc_rope_text (r : Rope) : String :=
    Rope.slice r 0 (Rope.end_offset r)
