/// Tests for `gd` LANDING -- the half of Phase 6 that was missing.
///
/// A SEPARATE FILE because the concern is separate: `lsp_client_tests.mo` pins
/// the DECODING of a `definition` answer into an `LspJump`, and this file pins
/// what the editor then DOES with it. The distinction matters because the
/// decode tests all passed while `gd` visibly did nothing: the answer reached
/// the status line and the caret never moved.
///
/// THE THREE CASES, one per test below:
///   * the target is already a buffer -- focus it and place the caret, in this
///     frame, with no IO at all;
///   * the target is another file -- remember the jump, so the open's fold can
///     place the caret when the bytes arrive;
///   * the target's URI is not a file -- report it and move nothing, because
///     there is no path to open.
use lib::model {Document, EditorState, EditorState.init, EditorState.active_of,
    EditorState.active_doc, EditorState.pending_jump_of, EditorState.status_of,
    EditorState.with_doc_added, EditorState.with_lsp_session, EditorMsg}
use lib::selection {Selections.primary_sel}
use lib::lsp_client {LspJump, LspSession, LspFeature, LspSession.jump_uri,
    LspSession.jump_line, LspSession.jump_offset}
use lib::commands {update, lsp_land_jump, fold_file_opened, lsp_place_caret}
use lib::types {Selections}
use toolkit::docstore {docstore_uri_of_path}

/// A jump naming `path` at source line `line` (1-based), wire character `char`.
def ldjump (path : String) (line : I64) (char : I64) : LspJump :=
    LspJump.mk (docstore_uri_of_path path) line char

/// The editor's primary caret offset.
def ld_caret (st : EditorState) : I64 :=
    match EditorState.active_doc st {
        Option.none => 0 - 1,
        Option.some doc =>
            match doc { { selections, .. } =>
                match Selections.primary_sel selections {
                    Option.some s => s.head,
                    Option.none => 0 - 1
                }
            }
    }

/// A state with ONE buffer over `text`, no path.
def ld_state (text : String) : EditorState :=
    EditorState.init (Document.of_text text) 24 80

/// A state with one buffer opened from `path`.
def ld_state_at (path : String) (text : String) : EditorState :=
    EditorState.init (Document.of_file path text) 24 80

// ── the caret actually moves ────────────────────────────────────────────

/// THE GATE: a same-file jump moves the caret to the target line's offset.
///
/// The text is three lines of known length, so the expected offset is the exact
/// byte position and not merely "somewhere else". Line 2 ("bbbb\n") starts at
/// byte 5, and wire character 2 within it is byte 7.
#[test]
def test_a_same_file_jump_moves_the_caret : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaaa\nbbbb\ncccc\n" in
    let j : LspJump := ldjump "/t.mo" 2 2 in
    I64.beq (ld_caret (lsp_place_caret st j)) 7

/// A jump's REPORT is the status line's business, and it must not be the only
/// effect -- the caret test above is the one that matters, but a landed jump
/// also has to say where it went.
#[test]
def test_a_landed_jump_reports_its_target : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaaa\nbbbb\n" in
    let after : EditorState := lsp_place_caret st (ldjump "/t.mo" 2 0) in
    String.contains (EditorState.status_of after) "definition:"

/// A jump to a line PAST THE END lands at the last line's start rather than
/// refusing: a server answering about text newer than ours is the ordinary
/// cause, and landing near the target beats not landing.
#[test]
def test_a_jump_past_the_last_line_still_lands : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaaa\nbbbb\n" in
    let landed : I64 := ld_caret (lsp_place_caret st (ldjump "/t.mo" 99 0)) in
    Bool.and (Bool.not (I64.beq landed (0 - 1))) (Bool.not (I64.lt landed 0))

/// A jump into a buffer that IS open FOCUSES that buffer, not merely moves the
/// caret in whichever one happened to be active -- otherwise `gd` lands in the
/// wrong file, which is worse than not landing.
#[test]
def test_a_jump_to_an_open_buffer_focuses_it : Bool :=
    let first : Document := Document.of_file "/a.mo" "aaa\n" in
    let second : Document := Document.of_file "/b.mo" "xxx\nyyy\n" in
    let st : EditorState := EditorState.with_doc_added (EditorState.init first 24 80) second in
    // `:e`/picker focus the NEW buffer, so start on /b.mo and jump back to /a.mo.
    let landed : EditorState := lsp_land_jump st (ldjump "/a.mo" 1 1) in
    I64.beq (EditorState.active_of landed) 0

// ── the not-yet-open case ───────────────────────────────────────────────

/// A jump to a file that is NOT open is REMEMBERED, because the caret cannot be
/// placed before the text is read. This is the state `fold_file_opened`
/// consumes.
#[test]
def test_a_jump_to_an_unopened_file_is_remembered : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    match EditorState.pending_jump_of (lsp_land_jump st (ldjump "/other.mo" 3 0)) {
        Option.some _ => true,
        Option.none => false
    }

/// The caret does NOT move when the target is an unopened file: there is
/// nothing to move it in yet, and moving it in the CURRENT buffer would be a
/// silent lie about where the user is.
#[test]
def test_a_jump_to_an_unopened_file_leaves_the_caret : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    let before : I64 := ld_caret st in
    I64.beq (ld_caret (lsp_land_jump st (ldjump "/other.mo" 3 0))) before

/// THE OTHER HALF: when the remembered file's read finishes, the caret lands.
/// The text is read as if `fold_file_opened` had just received it.
#[test]
def test_the_remembered_jump_lands_when_the_file_opens : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    let waiting : EditorState := lsp_land_jump st (ldjump "/other.mo" 2 1) in
    let opened : EditorState := fold_file_opened waiting "/other.mo" "xxxxx\nyyyyy\n" in
    // Line 2 starts at byte 6; wire character 1 within it is byte 7.
    I64.beq (ld_caret opened) 7

/// A remembered jump is CONSUMED, not kept: a second open must not replay it.
#[test]
def test_the_remembered_jump_is_cleared_after_it_lands : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    let waiting : EditorState := lsp_land_jump st (ldjump "/other.mo" 2 1) in
    let opened : EditorState := fold_file_opened waiting "/other.mo" "xxxxx\nyyyyy\n" in
    match EditorState.pending_jump_of opened {
        Option.none => true,
        Option.some _ => false
    }

/// An open for a DIFFERENT file does not steal the remembered jump: its target
/// is still waiting for its own file to arrive.
///
/// THIS IS THE LIFETIME RULE, and the test is what pinned it. Clearing the jump
/// on any open at all reads well until `gd` on `b.mo` is followed by an
/// unrelated `:e c.mo` -- then the answer the user asked for vanished and the
/// caret never moved, with nothing reported. A jump waits until its OWN file
/// arrives, and the failed-read path is what stops the wait being forever.
#[test]
def test_an_unrelated_open_does_not_consume_the_jump : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    let waiting : EditorState := lsp_land_jump st (ldjump "/other.mo" 2 1) in
    let opened : EditorState := fold_file_opened waiting "/third.mo" "zzz\n" in
    match EditorState.pending_jump_of opened {
        Option.some _ => true,
        Option.none => false
    }

/// A FAILED open clears the jump: the file it named cannot arrive, so the target
/// must not stay armed. `save_result` is the message a failed read answers with.
#[test]
def test_a_failed_open_clears_the_remembered_jump : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    let waiting : EditorState := lsp_land_jump st (ldjump "/gone.mo" 2 1) in
    match (update waiting (EditorMsg.save_result false "open failed: /gone.mo")) {
        Pair.pair after _ =>
            match EditorState.pending_jump_of after {
                Option.none => true,
                Option.some _ => false
            }
    }

// ── the not-a-file case ─────────────────────────────────────────────────

/// A non-`file:` URI has no path to open, so the answer is REPORTED and nothing
/// moves. Chasing it would mean inventing a buffer for a virtual document.
#[test]
def test_a_non_file_uri_is_reported_not_chased : Bool :=
    let st : EditorState := ld_state_at "/t.mo" "aaa\n" in
    let j : LspJump := LspJump.mk "untitled:Untitled-1" 3 0 in
    let after : EditorState := lsp_land_jump st j in
    Bool.and (String.contains (EditorState.status_of after) "definition:")
        (match EditorState.pending_jump_of after {
            Option.none => true,
            Option.some _ => false
        })

// ── end to end through the update ───────────────────────────────────────

/// THE COMMAND-LEVEL GATE: `gd`'s answer, folded through the real `update`,
/// moves the caret. The unit tests above call `lsp_place_caret` directly; this
/// one proves the fold actually reaches it, which is exactly the wiring that was
/// missing.
#[test]
def test_the_definition_answer_moves_the_caret_through_update : Bool :=
    let st : EditorState := ld_definition_state "/t.mo" "aaaa\nbbbb\ncccc\n" in
    match (update st (EditorMsg.lsp_frame ld_def_body)) {
        Pair.pair after _ => I64.beq (ld_caret after) 7
    }

/// A state whose session has a `definition` answer in flight for `path`.
def ld_definition_state (path : String) (text : String) : EditorState :=
    let doc : Document := Document.of_file path text in
    let base : EditorState := EditorState.init doc 24 80 in
    EditorState.with_lsp_session base (LspSession.record_request ld_ready_session 2 LspFeature.definition)

/// The session the answer is matched against: the handshake's `initialize`
/// response decoded, so the status is `ready` and the encoding is known.
def ld_ready_session : LspSession :=
    LspSession.receive (LspSession.new 24 80) ld_init_body

/// A successful `initialize` answer offering `utf-16`.
def ld_init_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"capabilities\":{\"positionEncoding\":\"utf-16\",",
        "\"definitionProvider\":true}}}"]

/// A `definition` answer (id 2) naming `/t.mo` line 2 (wire line 1),
/// characters 2..3.
def ld_def_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":[{\"uri\":\"file:///t.mo\",\"range\":{\"start\":{\"line",
        "\":1,\"character\":2},\"end\":{\"line\":1,\"character\":3}}}]}"]
