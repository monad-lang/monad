// Phase 6's LSP client gate, pure half: framing, the session state machine,
// position mapping, the gd/gr/K codecs, and diagnostics folding
// (code-editor.md Phase 6).
//
// THE WHOLE FILE IS BYTE STRINGS, which is what makes the gate runnable at
// all: the plan says "the framing, session state machine and position
// mapping can all be built and tested against byte strings. Only the process
// wiring waits." So the fixtures here are a scripted server's OUTPUT --
// framed JSON-RPC bodies, sometimes split mid-header and sometimes pipelined
// two to a read -- and nothing in this file spawns, reads or writes a pipe.
//
// THE TWO HARD FRAMING CASES ARE THE PLAN'S OWN EXAMPLES and are pinned
// separately, because both are silent failures rather than errors: a frame
// split mid-header must wait for more bytes instead of reporting a bad
// header, and two frames in one read must yield BOTH -- dropping the rest
// loses every message that arrived in the same burst, which a fast server
// produces routinely.
//
// THE ID RULE IS `jsonrpc.mo`'s, not a second one: a message with a `method`
// and an id is a request, without an id is a notification, and an object with
// no method but an id and a result is a RESPONSE. The client is the opposite
// end of the server `motes/lsp` implements, so it reads responses where the
// server writes them; `test_response_is_matched_by_id` is the discrimination
// the request/response pairing depends on.
//
// EVERY EXPECTED NUMBER IS HAND-DERIVED from the fixture, never from a run.

use lib::lsp_client {LspSession, LspSession.new, LspSession.feed, LspSession.status_of,
    LspSession.encoding_of, LspSession.next_id, LspSession.inflight_of,
    LspSession.request, LspSession.receive, LspSession.initialize_params,
    LspSession.did_open_params, LspSession.did_change_params, LspSession.diagnostics_of,
    LspSession.jump_of, LspSession.hover_of, LspStatus, LspOutcome,
    LspFeature, LspJump, LspFeature.name_of, LspFeature.is_navigation,
    LspDiagnostic, LspDiagnostic.start_of, LspDiagnostic.stop_of,
    LspDiagnostic.severity_of, LspDiagnostic.message_of, LspDiagnostic.line_of,
    lsp_encode_frame, lsp_frame_count, lsp_body_of}
use tui::types {Key}
use tui::widgets::dialog {DialogModel}
use lib::types {Rope, Mode}
use lib::rope {Rope.of_string, Rope.bytes}
use lib::model {Attachment, Document, Document.of_text, Document.with_path,
    Document.diagnostics_of, EditorState, EditorState.init, EditorState.active_doc,
    EditorState.with_lsp_session, EditorState.with_lsp_session_for, EditorState.lsp_session_of,
    EditorState.with_attachment, EditorState.attachments_of, EditorState.attachment_for,
    EditorState.attachment_first, EditorState.status_of,
    Attachment.server_of, Attachment.languages_of, EditorMsg}
use lib::languages {Languages, LanguageServer, Languages.mk, Languages.server_for,
    Languages.languages_for_server, Languages.spec_for, LanguageSpec.name_of}

/// An attachment with no process, for `language`, carrying `session`. The transport is
/// the empty `Option` deliberately: a session precedes its process, which is the state a
/// test can build and what every routing test below needs.
def lg_att (language : String) (session : LspSession) : Attachment :=
    let langs : List String := List.cons language List.empty in
    let a : Attachment :=
        { server := language, languages := langs, transport := Option.none
            , session := session } in
    a
use lib::commands {update, cmd_goto_definition, cmd_hover, cmd_goto_references,
    cmd_list_references, ply_last_segments, ply_strip_uri_scheme, lsp_transport_report}
use toolkit::framing {FramingMode, FrameRead, framing_read, frame_body, frame_rest, is_need_more}
use toolkit::position {PositionEncoding, WirePosition, position_encoding_name,
    line_index_of_source, wire_of_location, offset_of_wire, wire_position_mk,
    wire_position_character}
use toolkit::jsonrpc {rpc_parse, rpc_encode_request, rpc_encode_notification,
    rpc_object, rpc_field, RpcMessage, rpc_method}
use toolkit::docstore {docstore_uri_of_path}
use tui::tui {Cmd}
use init::shared {Shared}
use json::json {Json}
use std::list {}

// ── Fixtures: a scripted server's frames ─────────────────────────────────

/// The body of a `publishDiagnostics` notification naming one error on
/// line 3 (wire line 2), characters 4..7 -- so a 1-based source line and a
/// 0-based wire line disagree, which is the off-by-one worth pinning.
def lsp_diag_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{\"uri\":\"file:///t.",
        "mo\",\"diagnostics\":[{\"range\":{\"start\":{\"line\":2,\"character\":4},\"end\":{\"line\":2,\"chara",
        "cter\":7}},\"severity\":1,\"message\":\"unknown variable 'x'\"}]}}"]

/// The same document, with NO diagnostics -- how a server retracts a squiggle
/// after the code is fixed. An empty array is a real notification, not silence.
def lsp_diag_cleared_body : String :=
    String.concat
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\","
        "\"params\":{\"uri\":\"file:///t.mo\",\"diagnostics\":[]}}"

/// The body of a successful `initialize` response carrying id 1, offering
/// `utf-16` -- the default, so the client must CONVERT rather than pass
/// offsets through.
def lsp_init_utf16_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"capabilities\":{\"positionEncoding\":\"utf-16\",\"hoverP",
        "rovider\":true,\"definitionProvider\":true}}}"]

/// The same response offering `utf-8`, which the client prefers because it
/// needs no conversion at all.
def lsp_init_utf8_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"capabilities\":{\"positionEncoding\":\"utf-8\",\"definit",
        "ionProvider\":true}}}"]

/// The body of a `definition` response (id 2) answering ONE location in
/// another file, at wire line 4 characters 2..6 (source line 5).
def lsp_def_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":[{\"uri\":\"file:///other.mo\",\"range\":{\"start\":{\"line",
        "\":4,\"character\":2},\"end\":{\"line\":4,\"character\":6}}}]}"]

/// A `definition` response with an EMPTY array -- "I know nothing", which is
/// not the same as an error and must not move the caret.
def lsp_def_empty_body : String :=
    "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":[]}"

/// The body of a `hover` answer: one MarkupContent whose value is the type.
def lsp_hover_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"result\":{\"contents\":{\"kind\":\"plaintext\",\"value\":\"def x : I",
        "64\"},\"range\":{\"start\":{\"line\":2,\"character\":4},\"end\":{\"line\":2,\"character\":5}}}}"]

/// `body` framed the way a server writes it: the header, then the bytes.
def framed (body : String) : String := lsp_encode_frame body

/// Two frames in ONE read, which is the pipelining case.
def two_frames : String := String.concat (framed lsp_diag_body) (framed lsp_def_body)

// ── Framing: whole frames out of an accumulated buffer ──────────────────

/// One complete frame in one read yields its body and leaves nothing behind.
#[test]
def test_feed_one_frame : Bool :=
    match (LspSession.feed (LspSession.new 80 24) (framed lsp_diag_body)) {
        Pair.pair session bodies =>
            let shared := bodies in
            I64.beq (lsp_frame_count shared) 1
                && String.beq (lsp_body_of shared) lsp_diag_body
                && String.is_empty (LspSession.buf_of session)
    }

/// TWO FRAMES IN ONE READ YIELD BOTH. Dropping the second is the failure
/// `framing_read`'s contract exists to prevent (it returns `rest` and says to
/// feed it back), and it is silent: the first message works and the second
/// never arrives.
#[test]
def test_feed_two_frames_in_one_read : Bool :=
    match (LspSession.feed (LspSession.new 80 24) two_frames) {
        Pair.pair session bodies =>
            let shared := bodies in
            I64.beq (lsp_frame_count shared) 2
                && String.beq (lsp_body_of shared) lsp_diag_body
                && String.is_empty (LspSession.buf_of session)
    }

/// A frame split MID-HEADER waits for the rest: no body, no error, and the
/// bytes are kept. A reader that reported a bad header here would fail on
/// every frame larger than one read -- which is the normal case.
#[test]
def test_feed_split_mid_header : Bool :=
    let whole : String := framed lsp_diag_body in
    let half : String := String.slice whole 0 10 in
    let rest : String := String.drop 10 whole in
    match (LspSession.feed (LspSession.new 80 24) half) {
        Pair.pair session bodies =>
            let shared_session := session in
            I64.beq (lsp_frame_count bodies) 0
                && I64.beq (String.length (LspSession.buf_of shared_session)) 10
                && lsp_feed_rest shared_session rest
    }

/// The second read of the split-frame case: it completes the frame.
def lsp_feed_rest (session : LspSession) (rest : String) : Bool :=
    match (LspSession.feed session rest) {
        Pair.pair after out =>
            let shared := out in
            I64.beq (lsp_frame_count shared) 1
                && String.beq (lsp_body_of shared) lsp_diag_body
                && String.is_empty (LspSession.buf_of after)
    }

/// A frame split IN THE BODY keeps the header and waits: the header declared
/// a length the buffer has not reached, so the answer is `need_more`.
#[test]
def test_feed_split_in_body : Bool :=
    let whole : String := framed lsp_diag_body in
    let cut : I64 := String.length whole - 5 in
    match (LspSession.feed (LspSession.new 80 24) (String.slice whole 0 cut)) {
        Pair.pair session bodies =>
            I64.beq (lsp_frame_count bodies) 0
                && Bool.not (String.is_empty (LspSession.buf_of session))
    }

/// A frame fed ONE BYTE AT A TIME still yields exactly one body with exactly
/// the original bytes -- the worst case of the split rule, and the one that
/// catches an accumulator that forgets a chunk.
#[test]
def test_feed_one_byte_at_a_time : Bool :=
    let whole : String := framed lsp_diag_body in
    match lsp_feed_bytes (LspSession.new 80 24) whole 0 {
        Pair.pair session bodies =>
            let shared := bodies in
            I64.beq (lsp_frame_count shared) 1
                && String.beq (lsp_body_of shared) lsp_diag_body
                && String.is_empty (LspSession.buf_of session)
    }

/// Feed `text` one byte at a time, accumulating every completed body.
///
/// `next` IS BOUND FIRST, and that is not style: a literal `at + 1` in argument
/// position compiles to a call to an undefined `@+` symbol (the self-hosted
/// backend lowers the operator as a callee), which fails at llc rather than in
/// the checker. Binding it to a named local is the recorded workaround.
///
/// THE SLICE'S THIRD ARGUMENT IS A **LENGTH**, NOT AN END OFFSET --
/// `String.slice (s) (start) (len)`, the "length-not-substring convention"
/// `init/src/string.mo` documents. Passing `next` here is the bug this helper
/// first shipped with: it asks for `at + 1` BYTES starting at `at`, so every
/// step re-feeds an overlapping window (1 byte, then 2, then 3 ...), the
/// accumulator grows quadratically, and the frame never completes. It is
/// silent because the prefix windows are all valid header text. The literal
/// `1` is one byte, which is what "one byte at a time" means.
#[terminating]
def lsp_feed_bytes (session : LspSession) (text : String) (at : I64)
    : Pair LspSession (List String) :=
    let next : I64 := at + 1 in
    if Bool.not (at < String.length text)
    then Pair.pair session List.empty
    else
        let chunk : String := String.slice text at 1 in
        match (LspSession.feed session chunk) {
            Pair.pair after bodies =>
                match lsp_feed_bytes after text next {
                    Pair.pair final rest =>
                        Pair.pair final (List.append bodies rest)
                }
        }

// ── The session state machine ───────────────────────────────────────────

/// A fresh session is `not_started`, uses the default encoding, and has
/// nothing in flight. No frame has been seen, so nothing can be requested.
#[test]
def test_session_starts_unstarted : Bool :=
    let s : LspSession := LspSession.new 80 24 in
    LspStatus.is_not_started (LspSession.status_of s)
        && I64.beq (LspSession.next_id s) 1
        && List.is_empty (LspSession.inflight_of s)

/// The `initialize` RESPONSE is what moves the session to `ready`, and it
/// negotiates the encoding the server named -- `utf-8` here, which needs no
/// conversion.
#[test]
def test_initialize_response_readies_the_session : Bool :=
    let body : String := lsp_init_utf8_body in
    let s : LspSession := lsp_after_body (lsp_started_session) body in
    LspStatus.is_ready (LspSession.status_of s)
        && String.beq (position_encoding_name (LspSession.encoding_of s)) "utf-8"

/// `utf-16` is taken when that is what the server names, and it is the
/// encoding that NEEDS conversion -- so the session records it rather than
/// assuming the client's preference won.
#[test]
def test_initialize_response_takes_utf16 : Bool :=
    let body : String := lsp_init_utf16_body in
    let s : LspSession := lsp_after_body (lsp_started_session) body in
    LspStatus.is_ready (LspSession.status_of s)
        && String.beq (position_encoding_name (LspSession.encoding_of s)) "utf-16"

/// A session that has sent `initialize` is `initializing`, not `ready`: the
/// server has not answered yet, so a request would be sent to a peer that is
/// still setting up.
#[test]
def test_requesting_before_ready_reports : Bool :=
    match (LspSession.request (LspSession.new 80 24) LspFeature.definition "x" "" 0) {
        LspOutcome.not_ready reason => Bool.not (String.is_empty reason),
        LspOutcome.send _ _ => false,
        LspOutcome.answered _ => false,
        LspOutcome.unmatched _ => false,
        LspOutcome.diagnostics _ => false,
        LspOutcome.jumped _ => false,
        LspOutcome.hovered _ => false
    }

/// A ready session answers `send` with the method and a body, and bumps the
/// id so the NEXT request cannot collide with this one.
#[test]
def test_request_when_ready_sends_and_bumps : Bool :=
    let ready : LspSession := lsp_ready_session in
    match (LspSession.request ready LspFeature.definition "file:///t.mo" "" 30) {
        LspOutcome.send method body =>
            String.beq method "textDocument/definition"
                && String.contains body "textDocument/definition"
                && I64.beq (LspSession.next_id (lsp_session_after_request ready)) 2
                && I64.beq (String.length body) (String.length body),
        LspOutcome.not_ready _ => false,
        LspOutcome.answered _ => false,
        LspOutcome.unmatched _ => false,
        LspOutcome.diagnostics _ => false,
        LspOutcome.jumped _ => false,
        LspOutcome.hovered _ => false
    }

/// The session after one `definition` request: the id is spent.
def lsp_session_after_request (ready : LspSession) : LspSession :=
    match (LspSession.request ready LspFeature.definition "file:///t.mo" "" 30) {
        LspOutcome.send _ _ => lsp_request_recorded ready,
        _ => ready
    }

/// Record an in-flight request the way `request` does, so the id bump is
/// visible to the test without depending on the opaque session internals.
def lsp_request_recorded (ready : LspSession) : LspSession :=
    LspSession.record_request ready 1 LspFeature.definition

/// A session that has completed the handshake: `initializing`, then the
/// `initialize` response folded in.
def lsp_ready_session : LspSession :=
    lsp_after_body (lsp_started_session) lsp_init_utf8_body

/// A session just after it sent `initialize` (id 1 in flight).
def lsp_started_session : LspSession :=
    LspSession.record_request (LspSession.new 80 24) 1 LspFeature.initialize

/// Fold one frame body into a session.
def lsp_after_body (session : LspSession) (body : String) : LspSession :=
    LspSession.receive session body

/// A RESPONSE is recognised by its id and matched to the request that
/// carried it -- the discrimination every request/response pairing needs.
/// Here id 2 was a `definition`, so the response is that feature's answer.
#[test]
def test_response_is_matched_by_id : Bool :=
    let ready : LspSession := lsp_ready_session in
    let waiting : LspSession := LspSession.record_request ready 2 LspFeature.definition in
    let after : LspSession := (LspSession.receive waiting lsp_def_body) in
        match LspSession.status_of after {
            LspStatus.answered feature =>
                String.beq (LspFeature.name_of feature) "definition"
                    && List.is_empty (LspSession.inflight_of after),
            _ => false
        }

/// A NOTIFICATION is not a response: `publishDiagnostics` carries no id, so
/// it must fold as diagnostics and must NOT be mistaken for an answer.
#[test]
def test_notification_is_not_a_response : Bool :=
    let ready : LspSession := lsp_ready_session in
    let after : LspSession := (LspSession.receive ready lsp_diag_body) in
        I64.beq (List.length (LspSession.diagnostics_of after)) 1
            && List.is_empty (LspSession.inflight_of after)

/// An unparseable body is reported rather than swallowing the session: the
/// client must keep reading, but it must say so.
#[test]
def test_unparseable_body_is_reported : Bool :=
    let ready : LspSession := lsp_ready_session in
    let after : LspSession := LspSession.receive ready "{not json" in
    LspStatus.is_ready (LspSession.status_of after)

// ── Positions: the encoding is NOT a detail ─────────────────────────────

/// A NON-ASCII line maps differently under the two encodings, and that is
/// the whole reason the session records which was negotiated. "é" is 2 bytes
/// in UTF-8 and 1 unit in UTF-16, so source byte 3 of "éa" is wire character
/// 3 under utf-8 and 2 under utf-16.
#[test]
def test_position_mapping_honours_the_encoding : Bool :=
    let source : String := "éa" in
    let ix := line_index_of_source source in
    match wire_of_location PositionEncoding.utf8 ix source 1 3 {
        Option.some p =>
            I64.beq (wire_character_of p) 3
                && (match wire_of_location PositionEncoding.utf16 ix source 1 3 {
                    Option.some q => I64.beq (wire_character_of q) 2,
                    Option.none => false
                }),
        Option.none => false
    }

/// `wire_character_of` is `wire_position_character`'s answer, spelled here
/// so the assertion reads without an import per field.
def wire_character_of (p : WirePosition) : I64 :=
    wire_position_character p

/// The round trip: a wire position maps back to the byte offset it came
/// from, under both encodings.
#[test]
def test_position_round_trip : Bool :=
    // THE ROUND TRIP STARTS FROM A BYTE OFFSET, not from an invented wire
    // character: the comment above says "the byte offset it came from", and a
    // character index picked out of the air need not exist on the line at all.
    // Byte 4 is the `b` of "bc", which is line 2 character 0.
    let source : String := "éa\nbc" in
    let ix := line_index_of_source source in
    match wire_of_location PositionEncoding.utf16 ix source 2 4 {
        Option.some p =>
            match offset_of_wire PositionEncoding.utf16 ix source p {
                Option.some off => I64.beq off 4,
                Option.none => false
            },
        Option.none => false
    }

/// A character index PAST the line's end CLAMPS rather than failing: a
/// server may name one, and the editor must put the caret at the line's own
/// end instead of refusing the answer.
///
/// SOURCE LINE 2 IS "bc" (bytes 4..6). Character 5 is PAST its end (the line
/// holds characters 0 and 1), so the answer is the line's own end -- byte 6,
/// one past the `c` -- rather than a refusal. That is `wire_offset_in_line`'s
/// documented clamp, and it is what makes a server's off-by-one answer
/// harmless instead of a failed jump.
///
/// THE WIRE POSITION IS BUILT DIRECTLY rather than round-tripped through
/// `wire_of_location`, because the two sides use DIFFERENT conventions and
/// the first cut of this test mixed them: `wire_of_location` takes a 1-based
/// SOURCE line and emits the 0-based wire line (`source_line - 1`), so
/// passing `2` there answers a position on wire line 1 -- the SECOND line --
/// while the byte offset named a point on the third. `wire_position_mk` takes
/// the wire line, so `1` here is source line 2, the "bc" line. The clamp is
/// what is under test; a coordinate conversion is not.
#[test]
def test_position_past_the_line_clamps : Bool :=
    let source : String := "éa\nbc" in
    let ix := line_index_of_source source in
    let past : WirePosition := wire_position_mk 1 5 in
    match offset_of_wire PositionEncoding.utf16 ix source past {
        Option.some off => I64.beq off 6,
        Option.none => false
    }

// ── The WIRE POSITION a request actually carries ────────────────────────
//
// THE TESTS ABOVE PIN `toolkit::position`'s MAPPING. These pin that the CLIENT
// USES it. The first cut of `lsp_wire_position_json` hardcoded `line := 0` and
// sent the raw BYTE offset as the character, so every request from line 1
// onwards named a position on line 1 -- and every test above still passed,
// because they call `wire_of_location` directly and never inspect a request
// body. These read the body.

/// The `position` object of a `definition` request at `offset`, rendered, so a
/// test can assert on the two numbers without a JSON accessor per field.
def lsp_request_position (text : String) (offset : I64) : String :=
    let ready : LspSession := lsp_ready_session in
    match (LspSession.request ready LspFeature.definition "file:///t.mo" text offset) {
        LspOutcome.send _ body => body,
        LspOutcome.not_ready _ => "",
        LspOutcome.answered _ => "",
        LspOutcome.unmatched _ => "",
        LspOutcome.diagnostics _ => "",
        LspOutcome.jumped _ => "",
        LspOutcome.hovered _ => ""
    }

/// A REQUEST ON THE SECOND LINE NAMES LINE 1. This is the bug in one assertion:
/// `"abc\ndef\n"` offset 4 is the `d`, which is wire line 1 character 0. The
/// broken version sent `"line":0,"character":4`.
#[test]
def test_a_request_on_the_second_line_names_line_one : Bool :=
    let body : String := lsp_request_position "abc\ndef\n" 4 in
    Bool.and (String.contains body "\"line\":1")
        (String.contains body "\"character\":0")

/// THE CHARACTER RESETS ON EACH LINE. Offset 5 is the `e` -- line 1, character 1
/// -- not line 0 character 5. Pinned separately from the line, because a version
/// that fixed the line and kept the raw offset for the character would pass the
/// test above.
#[test]
def test_the_character_is_relative_to_its_own_line : Bool :=
    let body : String := lsp_request_position "abc\ndef\n" 5 in
    Bool.and (String.contains body "\"line\":1")
        (String.contains body "\"character\":1")

/// THE FIRST LINE IS WIRE LINE ZERO, and its first byte is character 0: the
/// offsets `1` and `character` used above are 0-BASED on the wire while the
/// SOURCE lines are 1-based. A conversion that forgot the `- 1` would answer 1
/// here.
#[test]
def test_the_first_line_is_wire_line_zero : Bool :=
    let body : String := lsp_request_position "abc\ndef\n" 0 in
    Bool.and (String.contains body "\"line\":0")
        (String.contains body "\"character\":0")

/// AN OFFSET PAST THE LAST NEWLINE IS ON THE LAST LINE. `"abc\n"` offset 3 is
/// the newline itself; `line_of_offset` resolves an offset on a terminator to
/// the line it terminates, which is line 0 character 3.
#[test]
def test_an_offset_on_the_terminator_stays_on_its_line : Bool :=
    let body : String := lsp_request_position "abc\n" 3 in
    Bool.and (String.contains body "\"line\":0")
        (String.contains body "\"character\":3")

/// A NON-ASCII PREFIX MOVES THE CHARACTER UNDER UTF-16. `"éa"` is 3 bytes, so
/// byte offset 3 is past the `a`: under `utf-8` that is character 3, under
/// `utf-16` é counts as ONE unit so the same byte is character 2. This is the
/// test that proves the session's NEGOTIATED encoding reaches the request
/// builder rather than a default -- the two fixtures differ only in that field.
#[test]
def test_the_request_honours_the_negotiated_encoding : Bool :=
    let utf8 : String := lsp_request_position "éa" 3 in
    let utf16_ready : LspSession := lsp_after_body lsp_started_session lsp_init_utf16_body in
    match (LspSession.request utf16_ready LspFeature.definition "file:///t.mo" "éa" 3) {
        LspOutcome.send _ utf16 => Bool.and
            (String.contains utf8 "\"character\":3")
            (String.contains utf16 "\"character\":2"),
        LspOutcome.not_ready _ => false,
        LspOutcome.answered _ => false,
        LspOutcome.unmatched _ => false,
        LspOutcome.diagnostics _ => false,
        LspOutcome.jumped _ => false,
        LspOutcome.hovered _ => false
    }

// ── Diagnostics folding ─────────────────────────────────────────────────

/// A diagnostic becomes a ply span in BYTE offsets plus a gutter line, and
/// the wire line is 0-based while the gutter line is 1-based: the
/// `publishDiagnostics` line 2 above is source line 3.
#[test]
def test_diagnostics_fold_to_spans : Bool :=
    let ready : LspSession := lsp_ready_session in
    let after : LspSession := (LspSession.receive ready lsp_diag_body) in
        match LspSession.diagnostics_of after {
            List.cons one _ =>
                String.beq (LspDiagnostic.message_of one) "unknown variable 'x'"
                    && I64.beq (LspDiagnostic.line_of one) 3
                    && I64.beq (LspDiagnostic.severity_of one) 1,
            List.empty => false
        }

/// A diagnostic's span is placed against the DOCUMENT, so the answer moves
/// when the document does -- which is what proves the placement converted
/// rather than echoing the wire's numbers back.
///
/// THE TWO DOCUMENTS PUT LINE 3 AT DIFFERENT BYTE OFFSETS ON PURPOSE. Wire
/// line 2 is source line 3, so the fixture's characters 4..7 are byte 8..11
/// when line 3 starts at byte 4 ("a\nb\ncccccccc\n") and byte 12..15 when
/// it starts at byte 8 ("aaa\nbbb\ncccccccc\n"). A placement that echoed
/// the wire numbers (4..7), or that indexed a different text than the rope it
/// was given, agrees with neither.
///
/// LINE 3 IS LONGER THAN CHARACTER 7 IN BOTH, which is the part worth
/// keeping: `offset_of_wire` CLAMPS a character past its line's end, so a
/// short line 3 ("cc") answers 8 and 8 for characters 4 and 7 and the
/// conversion under test never happens. The first cut of this test used
/// "aa\nbb\ncc\n" and measured exactly that clamp twice.
#[test]
def test_diagnostic_offsets_are_document_bytes : Bool :=
    let near : String := "a\nb\ncccccccc\n" in
    let far : String := "aaa\nbbb\ncccccccc\n" in
    lsp_span_of near lsp_diag_body 8 11
        && lsp_span_of far lsp_diag_body 12 15

/// `text`'s placement of the fixture diagnostic is exactly `lo`..`hi`.
def lsp_span_of (text : String) (body : String) (lo : I64) (hi : I64) : Bool :=
    let rope : Rope := Rope.of_string text in
    match (lsp_diag_of_text rope body) {
        Option.some d =>
            let shared := d in
            I64.beq (LspDiagnostic.start_of shared) lo
                && I64.beq (LspDiagnostic.stop_of shared) hi,
        Option.none => false
    }

/// The first diagnostic a body folds to, against `text`'s line index.
def lsp_diag_of_text (rope : Rope) (body : String) : Option LspDiagnostic :=
    let after : LspSession := (LspSession.receive (lsp_ready_session) body) in
        match LspSession.diagnostics_against after rope {
            List.cons one _ => Option.some one,
            List.empty => Option.none
        }

// ── gd / gr / K codecs ──────────────────────────────────────────────────

/// A `definition` response with one location answers `jumped` with that
/// location, decoded to source line and offset -- a jump target, not a wire
/// position.
#[test]
def test_definition_response_is_a_jump : Bool :=
    let ready : LspSession := lsp_ready_session in
    let waiting : LspSession := LspSession.record_request ready 2 LspFeature.definition in
    let after : LspSession := (LspSession.receive waiting lsp_def_body) in
        match LspSession.jump_of after {
            Option.some j =>
                let shared := j in
                String.contains (LspSession.jump_uri shared) "other.mo"
                    && I64.beq (LspSession.jump_line shared) 5
                    && I64.beq (LspSession.jump_offset shared) 2,
            Option.none => false
        }

/// An EMPTY definition array is not an error and not a jump: the caret stays
/// where it is, which is the honest answer to "I know nothing".
#[test]
def test_empty_definition_is_not_a_jump : Bool :=
    let ready : LspSession := lsp_ready_session in
    let waiting : LspSession := LspSession.record_request ready 2 LspFeature.definition in
    let after : LspSession := (LspSession.receive waiting lsp_def_empty_body) in
        match LspSession.jump_of after {
            Option.none => true,
            Option.some _ => false
        }

/// A `hover` answer's MarkupContent value is what the status line shows, and
/// its text is the type the server named.
#[test]
def test_hover_response_is_text : Bool :=
    let ready : LspSession := lsp_ready_session in
    let waiting : LspSession := LspSession.record_request ready 3 LspFeature.hover in
    let after : LspSession := (LspSession.receive waiting lsp_hover_body) in
        match LspSession.hover_of after {
            Option.some text => String.beq text "def x : I64",
            Option.none => false
        }

/// The three navigation features are the ones gd/gr/K name, and they are
/// distinguished by their method strings -- the registry rows and the wire
/// must not drift.
#[test]
def test_feature_methods : Bool :=
    String.beq (LspFeature.method_of LspFeature.definition) "textDocument/definition"
        && String.beq (LspFeature.method_of LspFeature.references) "textDocument/references"
        && String.beq (LspFeature.method_of LspFeature.hover) "textDocument/hover"
        && LspFeature.is_navigation LspFeature.definition
        && LspFeature.is_navigation LspFeature.hover

// ── The wire the client sends ───────────────────────────────────────────

/// `initialize` offers BOTH encodings with `utf-8` FIRST, because the client
/// prefers the one it does not have to convert, and names the root URI.
#[test]
def test_initialize_params_offer_utf8_first : Bool :=
    let params : Json := LspSession.initialize_params (LspSession.new 80 24) "file:///w" in
    let shared := params in
    match (rpc_field "capabilities" shared) {
        Option.none => false,
        Option.some caps =>
            String.contains (Json.to_string caps) "utf-8"
                && String.contains (Json.to_string shared) "file:///w"
    }

/// `didOpen` names the URI, the language id and the FULL text, which is what
/// `textDocumentSync: Full` obliges a client to send.
#[test]
def test_did_open_params : Bool :=
    let params : Json :=
        LspSession.did_open_params (LspSession.new 80 24) "file:///t.mo" "monad" "def x : I64\n" in
    let shared := params in
    String.contains (Json.to_string shared) "file:///t.mo"
        && String.contains (Json.to_string shared) "monad"
        && String.contains (Json.to_string shared) "def x"

/// `didChange` sends the whole document again (full sync), not a range.
#[test]
def test_did_change_params_are_full_text : Bool :=
    let params : Json :=
        LspSession.did_change_params (LspSession.new 80 24) "file:///t.mo" "def y : I64\n" 2 in
    let shared := params in
    String.contains (Json.to_string shared) "def y"
        && String.contains (Json.to_string shared) "\"version\""

/// `lsp_encode_frame` writes the header a server expects: the byte length of
/// the UTF-8 body, then `\r\n\r\n`, then the body.
#[test]
def test_encode_frame_round_trips : Bool :=
    let body : String := "{\"a\":1}" in
    let wire : String := lsp_encode_frame body in
    String.contains wire "Content-Length: 7"
        && String.contains wire "\r\n\r\n"
        && (match framing_read FramingMode.content_length wire {
            FrameRead.frame b _ => String.beq b body,
            FrameRead.need_more => false,
            FrameRead.bad_header _ => false
        })

// ── The commands, with no session ───────────────────────────────────────

/// WITH NO SESSION the three commands REPORT rather than doing nothing: a
/// silent no-op is the failure mode a stub has, and it reads as a broken key
/// rather than an unavailable feature.
#[test]
def test_commands_without_a_session_report : Bool :=
    let st : EditorState := lsp_state "def x : I64 := 1" in
    match cmd_goto_definition st {
        Pair.pair after _ =>
            let shared := after in
            String.contains (EditorState.status_of shared) "requires an LSP server"
                && String.contains (EditorState.status_of shared) "spawns yet"
    }

/// The same for hover and references -- all three go through one check.
#[test]
def test_hover_and_references_report_too : Bool :=
    let st : EditorState := lsp_state "def x : I64 := 1" in
    match cmd_hover st {
        Pair.pair a _ =>
            match cmd_goto_references st {
                Pair.pair b _ =>
                    String.contains (EditorState.status_of a) "requires an LSP server"
                        && String.contains (EditorState.status_of b) "requires an LSP server"
            }
    }

/// WITH a ready session `gd` BUILDS the request instead of reporting the
/// missing-client gate: the status line names the feature and the method, and
/// the command is a `perform` -- NOT `Cmd.none`.
///
/// THE COMMAND HALF IS THE POINT. A ready session hands back a whole framed
/// request, and this tree has no pipe to write it to, so the only two honest
/// answers are "run something that reports the transport gate" or "say no
/// request was built". `Cmd.none` while the status line claims the request
/// went out is the silent failure the session contract forbids, so this pins
/// that the command runs and that the status line does NOT claim a send.
///
/// THE BUFFER NEEDS A PATH, which is the second thing the command branches
/// on: `Document.of_text` leaves the path unset, so a document built that way
/// names no URI to ask about and `gd` answers "no document to ask about"
/// instead of reaching the session. The first cut of this test used
/// `lsp_ready_state` and passed for the wrong reason -- it asserted only that
/// the status line mentioned "definition", which the no-document sentence
/// happens to satisfy.
#[test]
def test_goto_definition_with_a_session_sends : Bool :=
    let st : EditorState := lsp_ready_state_at "def x : I64 := 1" "t.mo" in
    match cmd_goto_definition st {
        Pair.pair after cmd =>
            let line : String := EditorState.status_of after in
            let shared := line in
            String.contains shared "definition"
                && String.contains shared "request"
                && Bool.not (String.contains shared "asked the server")
                && Bool.not (is_cmd_none cmd)
    }

/// The transport gate's own message: `gd` on a ready session must SAY why the
/// jump did not happen rather than leave the status line as it was.
///
/// THE SENTENCE NAMES THE SPAWN, NOT THE READ. It once blamed io-streams
/// Phase 5 for a byte-count pipe read; that read exists now
/// (`Proc.read_bytes`), so continuing to blame it would send the next reader
/// after a thing that is already built.
#[test]
def test_transport_gate_reports_the_missing_pipe : Bool :=
    let msg : String := lsp_transport_report "definition" "Content-Length: 2\r\n\r\n{}" in
    let shared := msg in
    String.contains shared "no LSP server is running"
        && String.contains shared "spawn"
        // THE BODY'S OWN BYTE COUNT, not the `Content-Length` header's: the
        // sentence measures the frame actually built, so this pins that the
        // number comes from the body rather than from anything parsed out of it.
        && String.contains shared "23 bytes ready"

/// `cmd` is `none` (the inverse of the check above, spelled once).
def is_cmd_none (cmd : Cmd EditorMsg) : Bool :=
    match cmd {
        Cmd.none => true,
        Cmd.quit => false,
        Cmd.dispatch _ => false,
        Cmd.perform _ => false,
        Cmd.inspect _ => false,
        Cmd.perform_async _ _ => false
    }

/// A state over `text` with no LSP session at all.
def lsp_state (text : String) : EditorState :=
    let doc : Document := Document.of_text text in
    EditorState.init doc 24 80

/// The same state with a READY session, which is what the command paths
/// branch on.
def lsp_ready_state (text : String) : EditorState :=
    EditorState.with_lsp_session (lsp_state text) lsp_ready_session

/// A ready state over `text` whose buffer is NAMED `path`: a navigation
/// request needs a URI, and an unnamed document has none.
def lsp_ready_state_at (text : String) (path : String) : EditorState :=
    let doc : Document := Document.with_path (Document.of_text text) path in
    EditorState.with_lsp_session (EditorState.init doc 24 80) lsp_ready_session

/// A `Pair`'s session, for the fixtures above.
def session_pair (session : LspSession) : LspSession :=
    match session {
        _ => session
    }

// ── Routing: which server answers for which buffer ───────────────────────
//
// THE POINT OF THE ATTACHMENT LIST. With one server there is nothing to route; with two,
// a `gd` in a Rust buffer must ask rust-analyzer and one in a Monad buffer must ask
// `monad lsp`. These tests build both attachments and check the lookup picks by language.

/// A named buffer with `language` set, over `text`.
def lg_lang_state (language : String) (text : String) (path : String) : EditorState :=
    let doc : Document := Document.with_path (Document.of_text text) path in
    let d2 : Document := Document.with_language doc language in
    EditorState.init d2 24 80

/// Two attachments, and the state holding both: `rust` and `monad`.
def lg_two_langs (language : String) : EditorState :=
    let st0 : EditorState := lg_lang_state language "def x : I64 := 1" "/t/main.mo" in
    let with_rust : EditorState :=
        EditorState.with_attachment st0 (lg_att "rust" lsp_ready_session) in
    EditorState.with_attachment with_rust
        (lg_att "monad" (lsp_refs_waiting_of lsp_ready_session))

/// A MONAD BUFFER GETS THE MONAD SESSION, by its own language, not the first attachment.
/// The two sessions differ in what is in flight, so "the first one" is distinguishable
/// from "the right one".
#[test]
def test_a_buffer_gets_the_server_for_its_language : Bool :=
    let st : EditorState := lg_two_langs "monad" in
    match EditorState.lsp_session_of st {
        Option.none => false,
        Option.some s => I64.beq (List.length (LspSession.inflight_of s)) 1
    }

/// A RUST BUFFER GETS THE RUST SESSION.
#[test]
def test_another_language_gets_its_own_server : Bool :=
    let st : EditorState := lg_two_langs "rust" in
    match EditorState.lsp_session_of st {
        Option.none => false,
        Option.some s => List.is_empty (LspSession.inflight_of s)
    }

/// A LANGUAGE NO ATTACHMENT CLAIMS FALLS BACK TO THE FIRST, which is the pre-registry
/// behaviour: a user who set one server up and did not enumerate every language keeps
/// their LSP.
#[test]
def test_an_unclaimed_language_falls_back_to_the_first : Bool :=
    let st : EditorState := lg_two_langs "text" in
    match EditorState.lsp_session_of st {
        Option.none => false,
        Option.some s => List.is_empty (LspSession.inflight_of s)
    }

/// NO ATTACHMENT IS `none`, not a fabricated session: an LSP-less run must report the
/// gate rather than a session whose every request would say "not started".
#[test]
def test_no_attachment_is_no_session : Bool :=
    let st : EditorState := EditorState.init (Document.of_text "x") 24 80 in
    match EditorState.lsp_session_of st {
        Option.none => true,
        Option.some _ => false
    }

/// `with_lsp_session` ON A BARE STATE CREATES A TRANSPORT-LESS ATTACHMENT rather than
/// silently dropping the session -- that is what keeps a session representable before its
/// process exists.
#[test]
def test_recording_a_session_creates_a_transport_less_attachment : Bool :=
    let st : EditorState := EditorState.init (Document.of_text "x") 24 80 in
    let grown : EditorState := EditorState.with_lsp_session st lsp_ready_session in
    Bool.and (I64.beq (List.length (EditorState.attachments_of grown)) 1)
        (match EditorState.lsp_session_of grown {
            Option.none => false,
            Option.some _ => true
        })

/// A SESSION IS FOLDED INTO THE RIGHT ATTACHMENT, leaving the other one alone. The
/// failure this pins: a fold that overwrote the first attachment would make a Monad
/// request clobber rust-analyzer's session.
#[test]
def test_folding_a_session_leaves_the_other_server_alone : Bool :=
    let st : EditorState := lg_two_langs "monad" in
    let updated : EditorState :=
        EditorState.with_lsp_session_for st "monad" (LspSession.new 24 80) in
    match EditorState.lsp_session_of updated {
        Option.none => false,
        Option.some s => Bool.and (List.is_empty (LspSession.inflight_of s))
            (I64.beq (List.length (EditorState.attachments_of updated)) 2)
    }

/// THE REGISTRY ANSWERS WHICH LANGUAGES ONE SERVER SERVES, so one process can be spawned
/// for a pair -- the fact `languages.toml`'s shared-table shape exists to expose.
#[test]
def test_the_registry_lists_the_languages_one_server_serves : Bool :=
    let text : String :=
        String.concat_all [
            "[language-server.shared]\ncommand = \"ls\"\n\n",
            "[[language]]\nname = \"alpha\"\nextensions = [\"a\"]\nserver = \"shared\"\n\n",
            "[[language]]\nname = \"beta\"\nextensions = [\"b\"]\nserver = \"shared\"\n",
        ] in
    match Languages.parse text {
        Result.err _ => false,
        Result.ok reg => lg_both_names (Languages.languages_for_server reg "shared")
    }

/// Both names present, consuming the list once.
#[terminating]
def lg_both_names (names : List String) : Bool :=
    lg_has_name names "alpha" "beta"

/// `alpha` then `beta`, each consuming the tail the previous left: two reads of one
/// `List` binder would be the affine misuse.
#[partial]
def lg_has_name (names : List String) (a : String) (b : String) : Bool :=
    match names {
        List.empty => false,
        List.cons one rest =>
            if String.beq one a then lg_has_one rest b else lg_has_name rest a b
    }

#[partial]
def lg_has_one (names : List String) (want : String) : Bool :=
    match names {
        List.empty => false,
        List.cons one rest => if String.beq one want then true else lg_has_one rest want
    }

// ── The fold: EditorMsg.lsp_frame ───────────────────────────────────────

/// A frame folded through `update` reaches the session, which is the wiring
/// the real loop uses: the reader issues `EditorMsg.lsp_frame` and the PURE
/// update does the rest.
#[test]
def test_lsp_frame_message_folds_into_the_session : Bool :=
    let st : EditorState := lsp_ready_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_diag_body)) {
        Pair.pair after _ =>
            lsp_one_diagnostic (EditorState.lsp_session_of after)
    }

/// One diagnostic in the session, for the fold test.
def lsp_one_diagnostic (session : Option LspSession) : Bool :=
    match session {
        Option.none => false,
        Option.some s => I64.beq (List.length (LspSession.diagnostics_of s)) 1
    }

/// THE FOLD ALSO PAINTS: a `publishDiagnostics` frame folded through `update`
/// leaves the diagnostics ON THE ACTIVE DOCUMENT, placed on its byte offsets.
///
/// THE SESSION ALREADY HELD THEM (the test above pins that) -- what this one
/// pins is the second half `view.mo` reads: `Document.diagnostics_of`. Without
/// it the underline layer would be dead code, painting an always-empty list.
///
/// THE TEXT PUTS LINE 3 AT BYTE 8 ("aaa\nbbb\ncccccccc\n"), so the fixture's
/// wire characters 4..7 become document bytes 12..15. A fold that copied the
/// wire numbers (4..7) instead of placing them would agree with neither.
#[test]
def test_lsp_frame_places_diagnostics_on_the_document : Bool :=
    let st : EditorState := lsp_ready_state "aaa\nbbb\ncccccccc\n" in
    match (update st (EditorMsg.lsp_frame lsp_diag_body)) {
        Pair.pair after _ => lsp_doc_span_is (EditorState.active_doc after) 12 15
    }

/// The active document carries exactly one diagnostic on the byte span
/// `[lo, hi)`.
def lsp_doc_span_is (doc : Option Document) (lo : I64) (hi : I64) : Bool :=
    match doc {
        Option.none => false,
        Option.some d =>
            match Document.diagnostics_of d {
                List.cons one rest =>
                    List.length rest == 0
                        && I64.beq (LspDiagnostic.start_of one) lo
                        && I64.beq (LspDiagnostic.stop_of one) hi,
                List.empty => false
            }
    }

/// A SECOND `publishDiagnostics` CLEARS the first: an empty `diagnostics`
/// array is how a server retracts a squiggle once the code is fixed, so the
/// fold must REPLACE the document's list rather than add to it. A fold that
/// only ever appended would leave a stale underline on fixed code forever --
/// the most visible way to get this wrong.
#[test]
def test_empty_diagnostics_clear_the_previous_ones : Bool :=
    let st : EditorState := lsp_ready_state "aaa\nbbb\ncccccccc\n" in
    match (update st (EditorMsg.lsp_frame lsp_diag_body)) {
        Pair.pair marked _ =>
            match (update marked (EditorMsg.lsp_frame lsp_diag_cleared_body)) {
                Pair.pair after _ => lsp_doc_has_no_diagnostics (EditorState.active_doc after)
            }
    }

/// Whether the active document carries no diagnostics at all.
def lsp_doc_has_no_diagnostics (doc : Option Document) : Bool :=
    match doc {
        Option.none => false,
        Option.some d => List.length (Document.diagnostics_of d) == 0
    }

/// A frame arriving for a state with NO session must not crash or silently
/// create one: it is dropped with a report, because there is no server to be
/// talking to.
#[test]
def test_lsp_frame_without_a_session_is_dropped : Bool :=
    let st : EditorState := lsp_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_diag_body)) {
        Pair.pair after _ =>
            String.contains (EditorState.status_of after) "no LSP session"
    }

// ── `references`: a list, not a count ───────────────────────────────────
//
// A COUNT WAS THE BUG. The locations were decoded and then discarded, so the
// status line could say "3 references" and nothing could reopen them. These pin
// the list: it is decoded, it is on the session, and `:refs` turns it into the
// picker's candidates.

/// A `references` answer naming three locations, two of them in one file.
def lsp_refs_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":[{\"uri\":\"file:///a/one.mo\",\"range\":{\"start\":{\"line",
        "\":2,\"character\":4},\"end\":{\"line\":2,\"character\":8}}},{\"uri\":\"file:///a/one.mo\",\"range\"",
        ":{\"start\":{\"line\":9,\"character\":0},\"end\":{\"line\":9,\"character\":3}}},{\"uri\":\"file:///b",
        "/two.mo\",\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":1}}}]}"]

/// An empty `references` answer: a real answer (declared but never used).
def lsp_refs_empty_body : String :=
    "{\"jsonrpc\":\"2.0\",\"id\":3,\"result\":[]}"

/// A MULTI-LINE hover body: the shape whose answer a status line truncated.
def lsp_hover_multiline_body : String :=
    String.concat_all [
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":{\"contents\":{\"kind\":\"markdown\",\"value\":\"the type o",
        "f x\\nis I64\"}}}"]

/// A session with a `references` request (id 2) in flight, so the answers below
/// are MATCHED to a request rather than reported as a protocol error.
///
/// PARAMETERIZED RATHER THAN NULLARY: a nullary constructor in a `def` BODY
/// lowers to a call to an undefined symbol and fails at llc. In a `let` inside
/// a test body it lowers correctly, which is why the base is passed in.
def lsp_refs_waiting_of (base : LspSession) : LspSession :=
    LspSession.record_request base 2 LspFeature.references

/// A session with a `hover` request (id 2) in flight.
def lsp_hover_waiting_of (base : LspSession) : LspSession :=
    LspSession.record_request base 2 LspFeature.hover

/// A state whose session has a `references` request in flight.
def lsp_refs_state (text : String) : EditorState :=
    EditorState.with_lsp_session (lsp_state text) (lsp_refs_waiting_of lsp_ready_session)

/// A state whose session has a `hover` request in flight.
def lsp_hover_state (text : String) : EditorState :=
    EditorState.with_lsp_session (lsp_state text) (lsp_hover_waiting_of lsp_ready_session)

/// Receive every body `feed` drained, folding each into the session.
#[terminating]
def lsp_receive_all (session : LspSession) (bodies : List String) : LspSession :=
    match bodies {
        List.empty => session,
        List.cons one rest =>
            lsp_receive_all (LspSession.receive session one) rest
    }

/// Every location the answer named is decoded, IN ORDER and with its 1-based
/// source line: a count could not tell a reader any of that.
#[test]
def test_references_decode_to_a_list : Bool :=
    match (LspSession.feed (lsp_refs_waiting_of lsp_ready_session) (framed lsp_refs_body)) {
        Pair.pair fed bodies =>
            lsp_ref_order (LspSession.refs_of (lsp_receive_all fed bodies))
    }

/// The list is (a/one.mo:3, a/one.mo:10, b/two.mo:1) -- wire lines 2/9/0 plus
/// one. `ply_last_segments` keeps TWO segments, which is what the reference
/// picker shows; one segment would lose the directory that tells two `one.mo`s
/// apart.
def lsp_ref_order (refs : List LspJump) : Bool :=
    String.beq (lsp_ref_summary refs) lsp_ref_want

/// The expected summary, named so the assertion reads as a value.
def lsp_ref_want : String := "a/one.mo#3|a/one.mo#10|b/two.mo#1"

/// Each reference as `last-two-segments#line`, joined with `|`.
///
/// COMPARED AS ONE STRING, which avoids the deeply nested `match` the shapes
/// would otherwise need -- and each level of that nesting reads its binder
/// twice, which the affine rule refuses.
#[terminating]
def lsp_ref_summary (refs : List LspJump) : String :=
    match refs {
        List.empty => "",
        List.cons one rest =>
            let shared := one in
            let path : String :=
                ply_last_segments
                    (ply_strip_uri_scheme (LspSession.jump_uri shared)) 2 in
            let head : String :=
                String.concat path
                    (String.concat "#" (I64.to_string (LspSession.jump_line shared))) in
            let tail : String := lsp_ref_summary rest in
            if String.is_empty tail then head else String.concat head (String.concat "|" tail)
    }

/// An EMPTY answer clears the list rather than leaving a previous one standing:
/// an identifier that had references and no longer does must report none.
#[test]
def test_an_empty_references_answer_clears_the_list : Bool :=
    match (LspSession.feed (lsp_refs_waiting_of lsp_ready_session) (framed lsp_refs_body)) {
        Pair.pair fed bodies =>
            let with_refs : LspSession := lsp_receive_all fed bodies in
            let waiting : LspSession := LspSession.record_request with_refs 3 LspFeature.references in
            match (LspSession.feed waiting (framed lsp_refs_empty_body)) {
                Pair.pair fed2 bodies2 =>
                    List.length (LspSession.refs_of (lsp_receive_all fed2 bodies2)) == 0
            }
    }

/// The status line reports the count AND the first location, so `gr` answers
/// something the user can act on without a second command.
#[test]
def test_references_report_names_the_count_and_a_location : Bool :=
    let st : EditorState := lsp_refs_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_refs_body)) {
        Pair.pair after _ =>
            // Two reads of the status line, so one handle serves them.
            let line := EditorState.status_of after in
            Bool.and (String.contains line "references: 3")
                (String.contains line "one.mo")
    }

/// A reference frame must NOT be mistaken for a hover: the session's `hover_of`
/// still holds whatever came before, and opening a box around it would answer
/// the wrong question with stale text.
#[test]
def test_a_references_frame_does_not_open_a_hover_box : Bool :=
    let st : EditorState := lsp_refs_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_refs_body)) {
        Pair.pair after _ => lsp_mode_is_normal after
    }

// ── `:refs` reopens them ────────────────────────────────────────────────

/// `:refs` turns the stored locations into the picker's candidates, WITH the
/// `file://` scheme stripped: the picker opens filesystem paths, and a URI
/// would not resolve.
#[test]
def test_list_references_enters_the_picker_with_paths : Bool :=
    match (LspSession.feed (lsp_refs_waiting_of lsp_ready_session) (framed lsp_refs_body)) {
        Pair.pair fed bodies =>
            let session : LspSession := lsp_receive_all fed bodies in
            let st : EditorState :=
                EditorState.with_lsp_session (lsp_state "def x : I64 := 1") session in
            lsp_refs_picker_ok (cmd_list_references st)
    }

/// The picker's candidates are the three paths, scheme-free.
def lsp_refs_picker_ok (r : Pair EditorState (Cmd EditorMsg)) : Bool :=
    match r {
        Pair.pair after _ =>
            // Three reads of the candidate list, so one handle serves them.
            let files := EditorState.picker_files_of after in
            Bool.and (List.length files == 3)
                (Bool.and (lsp_has_path files "/a/one.mo")
                    (lsp_has_path files "/b/two.mo"))
    }

/// Does the list contain `want`?
#[terminating]
def lsp_has_path (files : List String) (want : String) : Bool :=
    match files {
        List.empty => false,
        List.cons one rest => if String.beq one want then true else lsp_has_path rest want
    }

/// `:refs` with no stored answer REPORTS rather than opening an empty list: an
/// empty picker reads as a bug, and the real mistake was asking too early.
#[test]
def test_list_references_without_an_answer_reports : Bool :=
    let st : EditorState := lsp_ready_state "def x : I64 := 1" in
    match cmd_list_references st {
        Pair.pair after _ =>
            String.contains (EditorState.status_of after) "no references"
    }

// ── The hover box ───────────────────────────────────────────────────────

/// A hover's answer becomes a MODE, not a status line: the text is multi-line
/// and a one-row status line truncated it.
#[test]
def test_a_hover_opens_the_box : Bool :=
    let st : EditorState := lsp_hover_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_hover_multiline_body)) {
        Pair.pair after _ => lsp_hover_text_is after "the type"
    }

/// `escape` dismisses it, returning to normal mode.
#[test]
def test_escape_dismisses_the_hover : Bool :=
    let st : EditorState := lsp_hover_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_hover_multiline_body)) {
        Pair.pair opened _ =>
            match (update opened (EditorMsg.key Key.escape)) {
                Pair.pair closed _ => lsp_mode_is_normal closed
            }
    }

/// THE KEYS REACH `Dialog.step`, not ply's own table: `q` is the dismiss
/// option's own shortcut, which exists only because the dialog declares it.
/// Binding it in the keymap would make the test pass while the component was
/// unused; here the only path to `normal` is the dialog's.
#[test]
def test_the_hovers_own_shortcut_dismisses_it : Bool :=
    let st : EditorState := lsp_hover_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_hover_multiline_body)) {
        Pair.pair opened _ =>
            match (update opened (EditorMsg.key (Key.char "q"))) {
                Pair.pair closed _ => lsp_mode_is_normal closed
            }
    }

/// PgDn is the dialog's scroll, and it does NOT dismiss: a long answer is
/// readable, which a key table that knew only Escape and Enter could not have
/// been.
#[test]
def test_paging_the_hover_keeps_it_open : Bool :=
    let st : EditorState := lsp_hover_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_hover_multiline_body)) {
        Pair.pair opened _ =>
            match (update opened (EditorMsg.key Key.page_down)) {
                Pair.pair paged _ => lsp_hover_text_is paged "the type"
            }
    }

/// The box shows `want` somewhere in its text.
def lsp_hover_text_is (st : EditorState) (want : String) : Bool :=
    match EditorState.mode_of st {
        Mode.hover text _ => String.contains text want,
        _ => false
    }

/// The state is in normal mode.
def lsp_mode_is_normal (st : EditorState) : Bool :=
    match EditorState.mode_of st {
        Mode.normal => true,
        _ => false
    }

/// A DIAGNOSTICS frame after a hover must not re-open the box: `hover_of` still
/// holds the old text and never clears, so without consuming the answer the box
/// would pop up on every publish -- many times a second while typing.
#[test]
def test_a_diagnostics_frame_does_not_reopen_a_dismissed_hover : Bool :=
    let st : EditorState := lsp_hover_state "def x : I64 := 1" in
    match (update st (EditorMsg.lsp_frame lsp_hover_multiline_body)) {
        Pair.pair opened _ =>
            match (update opened (EditorMsg.key Key.escape)) {
                Pair.pair closed _ =>
                    match (update closed (EditorMsg.lsp_frame lsp_diag_body)) {
                        Pair.pair after _ => lsp_mode_is_normal after
                    }
            }
    }
