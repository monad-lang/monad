// Ply's LSP client (code-editor.md Phase 6).
//
// THE PURE HALF, AND THAT IS THE PLAN'S SHAPE RATHER THAN A PLACEHOLDER.
// This module takes BYTES and answers VALUES -- a frame body in, a session
// out -- and the tests drive it with a scripted server's output. That split is
// what lets the whole state machine, the position mapping and the codecs be
// pinned without a server process anywhere in sight.
//
// WHAT STILL WAITS IS THE SPAWN, AND NOT THE READ. This header used to say the
// wiring was blocked on a byte-count pipe read in `std`, on the theory that
// `Proc.read_line` is newline-oriented and a fresh `FdStream` view per call
// would lose bytes past a terminator. The second half of that is wrong: the
// view names the same fd, and the runtime's carry table is keyed by FD, so
// nothing is lost between calls (`runtime/src/platform_posix.c`). The read
// exists now as `Proc.read_bytes`, which is `Stream.read` over the child's
// stdout. What is left is starting the server with `Proc.spawn` and holding
// its `Child` -- a value with no `Copy`, so it cannot live in this record
// (`motes/mcp_client/src/stdio.mo` keeps its child in the IO half instead).
// Until then the three commands report the gate by name (`lsp_unavailable`)
// rather than silently doing nothing.
//
// THE ID RULE IS `toolkit::jsonrpc`'s, NOT A SECOND ONE. The client is the
// opposite end of the server `motes/lsp` implements, so it reads RESPONSES
// where that server writes them; `rpc_parse` already classifies a message as
// request/notification/response by presence of `method` and `id`, and this
// module matches a response to the request that carried its id. A second
// reading of that rule would be a second implementation of the protocol's
// most load-bearing discrimination.
//
// NO IO HERE. Reading, writing and spawning are the wiring's job; this file
// is pure so a test can drive the whole state machine and the interpreter
// (`monad_eval`) can run any of it.
//
// NO DERIVES: this file holds function bodies, and a derive-bearing file must
// hold none (`motes/tui/src/types.mo`'s rule).

use init::shared {Shared}
use init::copy {Copy}
use json::json {Json}
use toolkit::framing {FramingMode, FrameRead, framing_read}
use toolkit::jsonrpc {RpcMessage, rpc_parse, rpc_field, rpc_method, rpc_id,
    rpc_encode_request, rpc_encode_notification}
use toolkit::position {PositionEncoding, LineIndex, LineInfo, WirePosition,
    line_index_of_source, line_at, line_of_offset, position_encoding_from_string,
    wire_of_location, offset_of_wire, wire_position_mk}
use lib::types {Rope, Selections}
use lib::instances {}
use lib::rope {Rope.to_string, Rope.of_string}

// ── The features gd/gr/K name ────────────────────────────────────────────

/// One LSP feature the editor asks for. The registry rows and the wire must
/// not drift, so the method string is derived HERE and nowhere else.
pub type LspFeature {
    initialize,
    definition,
    references,
    hover,
    /// `textDocument/completion`: what the server thinks could be typed here.
    ///
    /// THE ONE FEATURE THE EDITOR ASKS UNPROMPTED, which is why it is apart
    /// from `definition`/`references`/`hover`: those are bound to keys and a user
    /// asks for them, while a completion is a consequence of typing. It is still
    /// a REQUEST (not a notification), so it travels the same in-flight machinery.
    completion
}

/// The wire method `feature` names.
pub def LspFeature.method_of (f : LspFeature) : String :=
    match f {
        LspFeature.initialize => "initialize",
        LspFeature.definition => "textDocument/definition",
        LspFeature.references => "textDocument/references",
        LspFeature.hover => "textDocument/hover",
        LspFeature.completion => "textDocument/completion"
    }

/// The name the status line and a test use -- the FEATURE, not the method, so
/// a report reads "definition" rather than "textDocument/definition".
pub def LspFeature.name_of (f : LspFeature) : String :=
    match f {
        LspFeature.initialize => "initialize",
        LspFeature.definition => "definition",
        LspFeature.references => "references",
        LspFeature.hover => "hover",
        LspFeature.completion => "completion"
    }

/// Whether this feature is one of `gd`/`gr`/`K` -- the navigation features,
/// which are the ones that can move the caret or fill the status line.
pub def LspFeature.is_navigation (f : LspFeature) : Bool :=
    match f {
        LspFeature.initialize => false,
        LspFeature.definition => true,
        LspFeature.references => true,
        LspFeature.hover => true,
        // A COMPLETION MOVES NOTHING AND SAYS NOTHING: it offers a choice. So it is
        // not navigation, and the fold that lands a jump must not run for it.
        LspFeature.completion => false
    }

/// Whether `f` is `hover`. A named test rather than `is_navigation`: the fold
/// opens a BOX for a hover and a status line for the other two, so sharing a
/// status value is not the same as sharing a destination.
pub def LspFeature.is_hover (f : LspFeature) : Bool :=
    match f {
        LspFeature.hover => true,
        _ => false
    }

/// Whether `f` is `references`.
pub def LspFeature.is_references (f : LspFeature) : Bool :=
    match f {
        LspFeature.references => true,
        _ => false
    }

/// Whether `f` is `completion`.
///
/// A NAMED TEST RATHER THAN `is_navigation`'s INVERSE: a completion's answer opens
/// a SELECTION BOX, which is a third destination beside the jump and the hover box,
/// and a shared status value is not the same as a shared meaning.
pub def LspFeature.is_completion (f : LspFeature) : Bool :=
    match f {
        LspFeature.completion => true,
        _ => false
    }

/// Whether `m` names `f` -- the reverse lookup the response handler needs,
/// since an in-flight request records the feature and a response arrives with
/// only an id.
pub def LspFeature.is (f : LspFeature) (m : String) : Bool :=
    String.beq (LspFeature.method_of f) m

// ── A diagnostic, folded ─────────────────────────────────────────────────

/// One `publishDiagnostics` entry as the editor wants it: a source LINE
/// (1-based, the gutter's convention) and BYTE offsets into the buffer (the
/// editor's own), plus what to say about it.
///
/// THE OFFSETS ARE DOCUMENT BYTES, never wire characters. A wire position is
/// (0-based line, encoding-dependent character) and the editor's spans are
/// (byte offset in the rope), so a diagnostic that kept its wire numbers would
/// underline the wrong bytes on any line with a multi-byte character -- which
/// is why `diagnostics_against` takes the rope.
pub struct LspDiagnostic {
    line : I64,
    start : I64,
    stop : I64,
    severity : I64,
    message : String
}

/// The gutter line (1-based).
pub def LspDiagnostic.line_of (d : LspDiagnostic) : I64 := d.line

/// The first byte offset of the underline.
pub def LspDiagnostic.start_of (d : LspDiagnostic) : I64 := d.start

/// The byte offset one past the underline's last byte.
pub def LspDiagnostic.stop_of (d : LspDiagnostic) : I64 := d.stop

/// The LSP severity number (1 = error, 2 = warning, ...), passed through
/// rather than re-encoded, so the editor shows what the server said.
pub def LspDiagnostic.severity_of (d : LspDiagnostic) : I64 := d.severity

/// The server's message text.
pub def LspDiagnostic.message_of (d : LspDiagnostic) : String := d.message

// ── Where a definition landed ────────────────────────────────────────────

/// A `definition` answer that has been decoded: the file to open, the source
/// line to put the caret on, and the byte offset within it.
///
/// A JUMP TARGET, NOT A WIRE POSITION. The caller has to open the file and
/// place a caret, and neither of those speaks LSP, so the decode happens here
/// once rather than at every use.
pub struct LspJump {
    uri : String,
    line : I64,
    offset : I64
}

/// The file the definition is in.
pub def LspSession.jump_uri (j : LspJump) : String := j.uri

/// The SOURCE line (1-based) to put the caret on.
pub def LspSession.jump_line (j : LspJump) : I64 := j.line

/// The byte offset within that line.
pub def LspSession.jump_offset (j : LspJump) : I64 := j.offset

// ── The session state ────────────────────────────────────────────────────

/// Where the handshake has got to. `answered` and the three result statuses
/// are TRANSIENT: they describe the last response, which the fold consumes and
/// turns into a `jump_of`/`hover_of`/`diagnostics_of` read plus a return to
/// `ready`.
pub type LspStatus {
    not_started,
    initializing,
    ready,
    /// The last response was consumed; `f` is what it answered.
    answered (f : LspFeature),
    failed (reason : String)
}

/// Is the session fresh (nothing sent)?
pub def LspStatus.is_not_started (s : LspStatus) : Bool :=
    match s {
        LspStatus.not_started => true,
        _ => false
    }

/// Is the session ready to send a request?
pub def LspStatus.is_ready (s : LspStatus) : Bool :=
    match s {
        LspStatus.ready => true,
        _ => false
    }

/// What a `request` call answers: send this, or here is why not.
///
/// A VALUE RATHER THAN A `(String, String)` PAIR, because the not-ready case
/// carries no body and a caller must not have to invent one. `answered`,
/// `diagnostics`, `jumped` and `hovered` are the RECEIVE side's outcomes,
/// folded into the same type so a caller switches on one vocabulary.
pub type LspOutcome {
    /// Send `method` with `body`.
    send (method : String) (body : String),
    /// The session cannot send yet; `reason` says what is missing.
    not_ready (reason : String),
    /// A response arrived (nothing to send).
    answered (f : LspFeature),
    /// A notification was not one of ours.
    unmatched (method : String),
    /// Diagnostics arrived (nothing to send).
    diagnostics (count : I64),
    /// A definition landed.
    jumped (j : LspJump),
    /// A hover landed.
    hovered (text : String)
}

/// The session: what the handshake negotiated and what is waiting.
pub struct LspSession {
    /// Where the handshake has got to.
    status : LspStatus,
    /// The negotiated position encoding. Defaults to `utf-16` (the protocol's
    /// own default) until the server names one.
    encoding : PositionEncoding,
    /// The id the NEXT request will carry. Requests are 1-based because LSP
    /// ids are opaque but a reader debugging a transcript is not.
    next_id : I64,
    /// Requests sent but not yet answered: (id, feature). Empty is the normal
    /// state; a non-empty list means a response is outstanding.
    inflight : List (Pair I64 LspFeature),
    /// Bytes accumulated toward the next frame. The reader appends here and
    /// `feed` drains whole frames out of it.
    buf : String,
    /// The last `definition` answer, as a jump target.
    jump : Option LspJump,
    /// The last `references` answer: every location the server named, in the
    /// order it named them. A LIST rather than a count, because the editor
    /// lists them (`:refs`) and a count is an answer the user cannot act on.
    refs : List LspJump,
    /// The last `hover` answer.
    hover : Option String,
    /// The last `completion` answer: what the server offered at the caret.
    ///
    /// A LIST, because a completion is a CHOICE and the editor shows all of it. The
    /// list is replaced wholesale on every answer -- unlike `refs`, there is no
    /// "remember the last one" use, because a completion from a keystroke ago
    /// describes a prefix that no longer exists.
    completions : List LspCompletion,
    /// The diagnostics the server last published.
    diagnostics : List LspDiagnostic,
    /// The last thing that went wrong, for the status line.
    problem : String
}

/// A fresh session: nothing sent, the protocol's default encoding, id 1 next.
pub def LspSession.new (rows : I64) (cols : I64) : LspSession :=
    { status := LspStatus.not_started,
        encoding := PositionEncoding.utf16,
        next_id := 1,
        inflight := List.empty,
        buf := "",
        jump := Option.none,
        refs := List.empty,
        hover := Option.none,
        completions := List.empty,
        diagnostics := List.empty,
        problem := "" }

/// `LspSession` is an immutable value record whose fields are a status, a
/// position encoding, two `I64`s, three immutable lists, a `String` and two
/// `Option`s -- so a field-wise duplicate IS the right duplicate, the same
/// reading `Copy Mode` records in `instances.mo`.
///
/// IT LIVES HERE RATHER THAN IN `instances.mo` because `instances.mo` does not
/// import this module and a cycle is not worth creating for it; the rule that
/// instance bodies stay out of `types.mo` is about DERIVE-bearing files, and
/// this file has no derive.
///
/// WHY IT IS NEEDED AT ALL: the update chains calls (`lsp_set_jump` then
/// `{... with status := ...}`, `record_request` then `start`), and without an
/// instance the affine rule counts each `s` twice.
pub instance Copy LspSession {
    def copy (s : LspSession) : Pair LspSession LspSession :=
        let one : LspSession :=
            { status := s.status, encoding := s.encoding, next_id := s.next_id,
                inflight := s.inflight, buf := s.buf, jump := s.jump,
                refs := s.refs, hover := s.hover, completions := s.completions,
                diagnostics := s.diagnostics, problem := s.problem } in
        let two : LspSession :=
            { status := s.status, encoding := s.encoding, next_id := s.next_id,
                inflight := s.inflight, buf := s.buf, jump := s.jump,
                refs := s.refs, hover := s.hover, completions := s.completions,
                diagnostics := s.diagnostics, problem := s.problem } in
        Pair.pair one two
}

/// Where the handshake has got to.
pub def LspSession.status_of (s : LspSession) : LspStatus := s.status

/// The negotiated encoding.
pub def LspSession.encoding_of (s : LspSession) : PositionEncoding := s.encoding

/// The id the next request carries.
pub def LspSession.next_id (s : LspSession) : I64 := s.next_id

/// The requests awaiting an answer.
pub def LspSession.inflight_of (s : LspSession) : List (Pair I64 LspFeature) := s.inflight

/// The bytes accumulated toward the next frame.
pub def LspSession.buf_of (s : LspSession) : String := s.buf

/// The last `definition` answer.
pub def LspSession.jump_of (s : LspSession) : Option LspJump := s.jump

/// The last `references` answer.
pub def LspSession.refs_of (s : LspSession) : List LspJump := s.refs

/// The last `hover` answer.
pub def LspSession.hover_of (s : LspSession) : Option String := s.hover

/// The last `completion` answer.
pub def LspSession.completions_of (s : LspSession) : List LspCompletion := s.completions

/// The last published diagnostics.
pub def LspSession.diagnostics_of (s : LspSession) : List LspDiagnostic := s.diagnostics

/// The last problem, for a status line.
pub def LspSession.problem_of (s : LspSession) : String := s.problem

// ── Framing: bytes in, whole bodies out ──────────────────────────────────

/// Feed a chunk to the accumulator and peel every COMPLETE frame out of it.
///
/// The leftover stays in `buf_of`, which is the whole contract: `framing_read`
/// answers "need more" for a partial frame and hands back `rest` for the bytes
/// after a complete one, and BOTH must survive to the next read. Dropping the
/// rest is the silent failure this exists to prevent -- a fast server writes
/// two frames in one burst routinely, and the second would simply never
/// arrive.
///
/// THE LOOP IS BYTES, NOT FRAMES: a chunk may complete several frames, so this
/// keeps draining while a frame lands, and stops when the buffer needs more.
pub def LspSession.feed (s : LspSession) (chunk : String) : Pair LspSession (List String) :=
    // DESTRUCTURED, THEN REBUILT FIELD-WISE -- the shape `Copy EditorState`
    // uses, and for the same reason: `s.buf` here plus `s` in a record update
    // is two uses of one affine binder, and a `Shared` view of the session is
    // worse (a borrowed field concatenated onto an owned `String` is the
    // mis-lowering that made the accumulator grow instead of the frame
    // completing). Naming every field is verbose and it is the shape that
    // works on both hosts.
    match s {
        { status, encoding, next_id, inflight, buf, jump, refs, hover, completions,
            diagnostics, problem } =>
            match lsp_drain (String.concat buf chunk) List.empty {
                Pair.pair rest bodies =>
                    // THE REBUILT SESSION IS BOUND TO AN ANNOTATED LOCAL BEFORE
                    // IT IS PASSED, which is the repo's recorded rule: a bare
                    // struct literal in ARGUMENT position is read by the Rust
                    // host as a projection, and it reports
                    // `Pair.pair has no field named buf` at this line -- once
                    // per instantiation. The literal is fine as a `let` with a
                    // declared type, and that is the shape both hosts accept.
                    let rebuilt : LspSession :=
                        { status := status, encoding := encoding, next_id := next_id,
                            inflight := inflight, buf := rest, jump := jump,
                            refs := refs, hover := hover, completions := completions,
                            diagnostics := diagnostics, problem := problem } in
                    Pair.pair rebuilt (List.reverse bodies)
            }
    }

/// Drain every complete frame out of `buf`, accumulating bodies REVERSED (the
/// caller reverses once). `#[partial]` because the recursion is on the buffer
/// shrinking, which the checker cannot see through `frame_rest`.
#[partial]
def lsp_drain (buf : String) (acc : List String) : Pair String (List String) :=
    match framing_read FramingMode.content_length buf {
        FrameRead.need_more => Pair.pair buf acc,
        FrameRead.bad_header _reason => Pair.pair buf acc,
        FrameRead.frame body rest => lsp_drain rest (List.cons body acc)
    }

/// How many frame bodies a `feed` call produced.
///
/// A COUNT RATHER THAN A BOOLEAN, because the pipelining case is the one that
/// matters: two frames in one read must yield two, and a `Bool` could not say
/// so. `diagnostics`/`jumped`/`hovered` answer a different question (what the
/// frames MEANT), so this stays a plain length.
#[terminating]
pub def lsp_frame_count (bodies : List String) : I64 :=
    lsp_count_go bodies 0

#[terminating]
def lsp_count_go (bodies : List String) (n : I64) : I64 :=
    match bodies {
        List.empty => n,
        List.cons _ rest => lsp_count_go rest (n + 1)
    }

/// The first frame body a `feed` call produced, or `""` when it produced none.
///
/// THE HEAD IS THE OLDEST FRAME, which is the order a server's messages must be
/// applied in: `feed` reverses its accumulator once, so a caller reading the
/// head gets the first message that arrived rather than the last.
pub def lsp_body_of (bodies : List String) : String :=
    match bodies {
        List.empty => "",
        List.cons first _ => first
    }

/// A body framed the way a server writes it: `Content-Length: <bytes>`, a
/// blank line, then the body. The count is over the UTF-8 BYTES, not the
/// characters -- the mistake that makes every non-ASCII message fail.
pub def lsp_encode_frame (body : String) : String :=
    String.concat "Content-Length: "
        (String.concat (I64.to_string (String.length body))
            (String.concat "\r\n\r\n" body))

// ── Recording and sending ────────────────────────────────────────────────

/// Record that request `id` for `f` is now in flight, and spend the id. The
/// one place `next_id` moves, so a request and the id it will be answered
/// under cannot disagree.
///
/// PUBLIC because the handshake's `initialize` is recorded before any response
/// exists (`session_start`), and a test drives the same transition.
pub def LspSession.record_request (s : LspSession) (id : I64) (f : LspFeature) : LspSession :=
    { s with
        inflight := List.append s.inflight (List.cons (Pair.pair id f) List.empty),
        next_id := id + 1 }

/// Start the handshake: record `initialize` as in flight and move to
/// `initializing`. Separate from `request` because the handshake is not a
/// navigation feature and its params are different.
pub def LspSession.start (s : LspSession) : LspSession :=
    { (LspSession.record_request s (LspSession.next_id s) LspFeature.initialize) with
        status := LspStatus.initializing }

/// Ask for `f` at `offset` in `uri`.
///
/// THE TEXT IS A PARAMETER, not something this module can look up: the wire
/// position needs the document's line index and its UTF-16 accounting, and
/// `uri` is not a buffer. A caller that has only an offset cannot send a
/// position -- which is exactly how the first cut came to send line 0.
///
/// A SESSION THAT CANNOT SEND ANSWERS `not_ready` WITH A REASON. That is the
/// difference between a feature that is unavailable and a key that does
/// nothing: the status line can say the first, and a user reads the second as
/// a broken editor.
pub def LspSession.request (s : LspSession) (f : LspFeature) (uri : String) (text : String)
    (offset : I64) : LspOutcome :=
    let f2 := f in
    match s.status {
        LspStatus.ready =>
            let params : Json := lsp_position_params s uri text offset in
            LspOutcome.send (LspFeature.method_of f2)
                (rpc_encode_request (lsp_id_json s.next_id)
                    (LspFeature.method_of f2) params),
        LspStatus.not_started => LspOutcome.not_ready lsp_not_started_reason,
        LspStatus.initializing => LspOutcome.not_ready lsp_initializing_reason,
        LspStatus.failed reason => LspOutcome.not_ready reason,
        LspStatus.answered _ => LspOutcome.not_ready lsp_not_started_reason
    }

/// The reason a `not_started` session cannot answer: the gate, named.
///
/// IT NAMES THE SPAWN, which is what is genuinely missing. The byte-count read
/// this sentence used to name exists (`Proc.read_bytes`), so pointing a reader
/// there would send them after finished work.
pub def lsp_unavailable : String :=
    "requires an LSP server, which nothing spawns yet (the framing and reads are built)"

/// The `not_started` reason, which is the gate's own sentence.
pub def lsp_not_started_reason : String := lsp_unavailable

/// The `initializing` reason: the server has not answered `initialize` yet.
pub def lsp_initializing_reason : String := "LSP session is initializing"

/// An id as JSON -- the number the request carries.
def lsp_id_json (n : I64) : Json := Json.make_num_int n

/// The `textDocument/position` params a navigation request carries.
def lsp_position_params (s : LspSession) (uri : String) (text : String) (offset : I64) : Json :=
    Json.make_object_pairs
        [Pair.pair "textDocument" (Json.make_object_pairs [Pair.pair "uri" (Json.make_str uri)]),
            Pair.pair "position" (lsp_wire_position_json s text offset)]

/// One wire position as JSON. `line` is 0-BASED on the wire, which is what
/// `wire_of_location` already answers (`source_line - 1`).
def lsp_wire_position_at (line : I64) (character : I64) : Json :=
    Json.make_object_pairs
        [Pair.pair "line" (Json.make_num_int line),
            Pair.pair "character" (Json.make_num_int character)]

/// The wire JSON for a known source line. `ix` is spent once, on the one call
/// that needs it: `LineIndex` has no `Copy` instance, so reading it twice is an
/// affine misuse rather than a slow path.
def lsp_wire_position_of (enc : PositionEncoding) (ix : LineIndex) (text : String)
    (source_line : I64) (offset : I64) : Json :=
    match wire_of_location enc ix text source_line offset {
        Option.none => lsp_wire_position_at 0 0,
        Option.some p => match p { { line, character } => lsp_wire_position_at line character }
    }

/// A byte offset as a wire position, using the session's negotiated encoding
/// and the DOCUMENT's line index.
///
/// THE THREE NUMBERS ARE NOT INTERCHANGEABLE, and this def's first cut treated
/// them as if they were: it sent `line := 0` with `character := offset` -- the raw
/// BYTE offset as the character of the FIRST line. So every request from line 1
/// onwards named a position on line 0. It was silent because a server answers a
/// valid-but-wrong position with a wrong answer rather than an error, and nothing
/// in this file's tests asked what the position said.
///
/// The conversion is `toolkit::position`'s, in the direction it is built for:
/// `line_of_offset` gives the 1-based SOURCE line and `wire_of_location` applies
/// `enc` -- UTF-16 counts code UNITS, so a line holding an accented letter needs a
/// different character index than the byte delta.
///
/// An offset outside a hand-built empty index answers the zero position rather
/// than refusing: a nonsense position is a server's `null`, while a client that
/// will not ask is a key that does nothing.
def lsp_wire_position_json (s : LspSession) (text : String) (offset : I64) : Json :=
    let enc : PositionEncoding := s.encoding in
    let ix := line_index_of_source text in
    match line_of_offset ix offset {
        Option.none => lsp_wire_position_at 0 0,
        Option.some source_line => lsp_wire_position_of enc ix text source_line offset
    }

// ── Receiving ────────────────────────────────────────────────────────────

/// Fold one frame body into the session.
///
/// THE CLASSIFICATION IS `jsonrpc.mo`'s: `rpc_parse` already decides request vs
/// notification vs response, so this matches on its constructors rather than
/// re-reading the JSON. A RESPONSE is matched to the request that carried its
/// id; anything unmatched is reported but does not disturb the session.
pub def LspSession.receive (s : LspSession) (body : String) : LspSession :=
    match rpc_parse body {
        RpcMessage.unparseable why => { s with problem := String.concat "unparseable LSP frame: " why },
        RpcMessage.notification method _ =>
            if String.beq method "textDocument/publishDiagnostics"
            then lsp_note_diagnostics s body
            else { s with problem := String.concat "unhandled notification: " method },
        RpcMessage.request id method _ =>
            { s with problem :=
                String.concat_all ["unexpected request: ", method, " id ", Json.to_string id] },
        RpcMessage.response id result =>
            lsp_fold_response s id (Option.some result),
        RpcMessage.failure id code message =>
            { s with problem :=
                String.concat_all ["LSP error ", I64.to_string code, ": ", message] }
    }

/// Consume the transient `answered` status, leaving the session `ready`.
///
/// A NOTIFICATION DOES NOT MOVE THE STATUS, which is right -- it is not an
/// answer to anything -- but it leaves the PREVIOUS response's `answered` in
/// place. That is a trap for any reader that asks "was the last thing a hover?"
/// when a diagnostics frame arrives: the hover's own status is still there, so
/// a box already dismissed would be reopened. The fold calls this once it has
/// READ the answer, which is what "transient" means.
pub def LspSession.consume_answer (s : LspSession) : LspSession :=
    match s.status {
        LspStatus.answered _ => { s with status := LspStatus.ready },
        _ => s
    }

/// Fold a RESPONSE whose id was `id`: find the feature it answers, and route
/// the result.
///
/// A RESPONSE TO A REQUEST WE DID NOT SEND is a server bug, and the session
/// keeps going with a report -- unlike a failure, which may mean the server is
/// gone. The `initialize` answer is the one that moves the session to `ready`
/// and negotiates the encoding.
def lsp_fold_response (s : LspSession) (id : Json) (result : Option Json) : LspSession :=
    match lsp_take_inflight s.inflight (Shared.of id) List.empty {
        Pair.pair found rest =>
            match found {
                Option.none => { s with problem := "response to an unknown id" },
                Option.some f => lsp_route_result { s with inflight := rest } f result
            }
    }

/// Route a response to the feature it answers: `initialize` readies the
/// session, `definition` decodes a jump, `hover` extracts the text.
def lsp_route_result (s : LspSession) (f : LspFeature) (result : Option Json) : LspSession :=
    match f {
        LspFeature.initialize => lsp_negotiate_encoding s result,
        LspFeature.definition =>
            { (lsp_set_jump s result) with status := LspStatus.answered LspFeature.definition },
        LspFeature.references =>
            { (lsp_set_references s result) with status := LspStatus.answered LspFeature.references },
        LspFeature.hover =>
            { (lsp_set_hover s result) with status := LspStatus.answered LspFeature.hover },
        LspFeature.completion =>
            { (lsp_set_completions s result) with
                status := LspStatus.answered LspFeature.completion }
    }

/// Take the in-flight entry whose id matches `id`, returning it and the rest.
/// Ids are compared as rendered JSON, which is how `rpc_parse` hands them over
/// (`rpc_id` is a `Json` node, not a number, because LSP allows a string).
#[terminating]
def lsp_take_inflight (inflight : List (Pair I64 LspFeature)) (id : Shared Json) (acc : List (Pair I64 LspFeature))
    : Pair (Option LspFeature) (List (Pair I64 LspFeature)) :=
    match inflight {
        List.empty => Pair.pair Option.none (List.reverse acc),
        List.cons one rest =>
            match one {
                Pair.pair want f =>
                    if String.beq (I64.to_string want) (Shared.read_with (fn j => lsp_id_text j) id)
                    then Pair.pair (Option.some f) (List.append (List.reverse acc) rest)
                    else lsp_take_inflight rest id (List.cons one acc)
            }
    }

/// A response's id as text, for comparison with the integer we recorded.
/// A number id is rendered without quotes; a string id keeps them, which makes
/// a numeric match impossible to confuse with a text one.
///
/// `id` is an owned parameter read three times, so it is reached through a BARE
/// alias (`let j := id`): the affine rule exempts an unannotated alias from the
/// use count, which is the language's own way of saying "read this many times"
/// (`view-migration-state.md` rule 3). The old spelling minted a `Shared` and
/// read through it, which allocated for no reason and went through an API that
/// could hand out owners.
def lsp_id_text (id : Json) : String :=
    let j := id in
    match Json.get_num j {
        Result.ok num =>
            match (Json.get_num_i64 (Result.ok num)) {
                Result.ok n => I64.to_string n,
                Result.err _ => Json.to_string j
            },
        Result.err _ => Json.to_string j
    }

// ── The handshake ────────────────────────────────────────────────────────

/// Read the `positionEncoding` the server named and record it, moving to
/// `ready`.
///
/// `utf-8` IS PREFERRED WHEN OFFERED because it needs no conversion at all;
/// the protocol's default is `utf-16`, so a server that names nothing gets
/// conversion rather than a silently wrong column. That choice is the
/// session's to remember, which is why it is stored rather than re-derived.
def lsp_negotiate_encoding (s : LspSession) (result : Option Json) : LspSession :=
    let enc : PositionEncoding :=
        match lsp_encoding_from_result result {
            Option.some e => e,
            Option.none => s.encoding
        } in
    { s with status := LspStatus.ready, encoding := enc }

/// The encoding a `initialize` result names, if any.
def lsp_encoding_from_result (result : Option Json) : Option PositionEncoding :=
    match result {
        Option.none => Option.none,
        Option.some r =>
            match (rpc_field "capabilities" r) {
                Option.none => Option.none,
                Option.some caps =>
                    match (rpc_field "positionEncoding" caps) {
                        Option.none => Option.none,
                        Option.some e =>
                            match Json.get_str e {
                                Result.ok name => position_encoding_from_string name,
                                Result.err _ => Option.none
                            }
                    }
            }
    }

/// The `initialize` params: the two encodings offered with `utf-8` FIRST
/// (the one that needs no conversion), and the workspace root.
pub def LspSession.initialize_params (s : LspSession) (root_uri : String) : Json :=
    Json.make_object_pairs
        [Pair.pair "processId" (Json.make_null),
            Pair.pair "rootUri" (Json.make_str root_uri),
            Pair.pair "capabilities"
                (Json.make_object_pairs
                    [Pair.pair "general"
                        (Json.make_object_pairs
                            [Pair.pair "positionEncodings"
                                (Json.make_array
                                    [Json.make_str "utf-8", Json.make_str "utf-16"])])])]

/// The `textDocument/didOpen` params: the URI, the language id and the FULL
/// text, which is what full sync obliges a client to send.
pub def LspSession.did_open_params (s : LspSession) (uri : String) (language_id : String) (text : String)
    : Json :=
    Json.make_object_pairs
        [Pair.pair "textDocument"
            (Json.make_object_pairs
                [Pair.pair "uri" (Json.make_str uri),
                    Pair.pair "languageId" (Json.make_str language_id),
                    Pair.pair "version" (Json.make_num_int 1),
                    Pair.pair "text" (Json.make_str text)])]

/// The `textDocument/didClose` params: just the URI. A close carries no content
/// -- the server drops its copy, and that is the whole notification.
pub def LspSession.did_close_params (s : LspSession) (uri : String) : Json :=
    Json.make_object_pairs
        [Pair.pair "textDocument" (Json.make_object_pairs [Pair.pair "uri" (Json.make_str uri)])]

/// The `textDocument/didChange` params: the whole document again, at
/// `version`. Full sync means the content is the text, not a range edit.
pub def LspSession.did_change_params (s : LspSession) (uri : String) (text : String) (version : I64)
    : Json :=
    Json.make_object_pairs
        [Pair.pair "textDocument"
            (Json.make_object_pairs
                [Pair.pair "uri" (Json.make_str uri),
                    Pair.pair "version" (Json.make_num_int version)]),
            Pair.pair "contentChanges"
                (Json.make_array
                    [Json.make_object_pairs
                        [Pair.pair "text" (Json.make_str text)]])]

// ── Decoding a definition ────────────────────────────────────────────────

/// Decode a `definition` result into a jump target. An EMPTY array is `none`
/// -- "I know nothing", which must not move the caret.
def lsp_set_jump (s : LspSession) (result : Option Json) : LspSession :=
    { s with jump := lsp_jump_from_result result }

/// Decode a `references` result into the list of locations it names.
///
/// A LIST, NOT A COUNT. The count is what the status line can say in one row,
/// but the editor also lists the locations (`:refs`), and a count cannot be
/// turned back into them. Decoding once here keeps both readers honest: the
/// status line reports `List.length`, and the list is what gets shown.
///
/// AN EMPTY ARRAY IS AN EMPTY LIST, not an error: "no references" is a real
/// answer (the identifier is declared but never used), and it must replace a
/// previous answer rather than leave it standing.
def lsp_set_references (s : LspSession) (result : Option Json) : LspSession :=
    { s with refs := lsp_locations_from_result result }

/// The locations a `references` result names, in the server's order.
pub def lsp_locations_from_result (result : Option Json) : List LspJump :=
    match result {
        Option.none => List.empty,
        Option.some r =>
            match Json.get_array r {
                Result.err _ => List.empty,
                Result.ok items => lsp_locations_of items
            }
    }

/// Every item that decodes to a location, dropping any that do not.
///
/// A DROPPED ITEM IS NOT AN ERROR: one malformed location in a batch of fifty
/// should not lose the other forty-nine, and the editor has no way to report a
/// per-item problem that would help. The count it shows is the count it can
/// jump to, which is the honest number.
#[terminating]
def lsp_locations_of (items : List Json) : List LspJump :=
    match items {
        List.empty => List.empty,
        List.cons one rest =>
            match lsp_location_jump one {
                Option.none => lsp_locations_of rest,
                Option.some j => List.cons j (lsp_locations_of rest)
            }
    }

/// The jump a `definition` result names, if it names exactly one.
def lsp_jump_from_result (result : Option Json) : Option LspJump :=
    match result {
        Option.none => Option.none,
        Option.some r =>
            match Json.get_array r {
                Result.err _ => Option.none,
                Result.ok items =>
                    match items {
                        List.empty => Option.none,
                        List.cons first _ => lsp_location_jump first
                    }
            }
    }

/// One `Location` as a jump target: its uri and its start position, converted
/// to a 1-based source line (the gutter's convention).
///
/// `loc` is an owned parameter read twice, so a bare alias carries the reads
/// (see `lsp_id_text` for why that is the idiom and not a workaround).
def lsp_location_jump (loc : Json) : Option LspJump :=
    let j := loc in
    match rpc_field "uri" j {
        Option.none => Option.none,
        Option.some u =>
            match Json.get_str u {
                Result.err _ => Option.none,
                Result.ok uri =>
                    match rpc_field "range" j {
                        Option.none => Option.none,
                        Option.some range => lsp_jump_at uri range
                    }
            }
    }

/// The jump for a location `uri` whose `range` starts on the wire line the
/// range names. Wire lines are 0-based; source lines are 1-based.
def lsp_jump_at (uri : String) (range : Json) : Option LspJump :=
    match rpc_field "start" range {
        Option.none => Option.none,
        Option.some start =>
            let j := start in
            match rpc_field "line" j {
                Option.none => Option.none,
                Option.some l =>
                    match Json.get_num_i64 (Json.get_num l) {
                        Result.err _ => Option.none,
                        Result.ok wire_line =>
                            // BOUND FIRST: `wire_line + 1` in ARGUMENT position
                            // lowers to a call to an undefined `@+` symbol and
                            // fails at llc, not in the checker (the hazard the
                            // test file's `lsp_feed_bytes` records).
                            let source_line : I64 := wire_line + 1 in
                            Option.some (LspJump.mk uri source_line
                                (lsp_number_field "character" j))
                    }
            }
    }

/// An integer field's value, or 0 when it is absent or not a number -- a
/// zero-width location is legal and reads as "the start of the line".
def lsp_number_field (key : String) (j : Json) : I64 :=
    match rpc_field key j {
        Option.none => 0,
        Option.some v =>
            match Json.get_num_i64 (Json.get_num v) {
                Result.ok n => n,
                Result.err _ => 0
            }
    }

// ── Decoding a hover ─────────────────────────────────────────────────────

/// Decode a `hover` result into the text the status line shows.
def lsp_set_hover (s : LspSession) (result : Option Json) : LspSession :=
    { s with hover := lsp_hover_from_result result }

/// The text of a `hover` result: a `MarkupContent`'s `value`, or a plain
/// string, or the first item of an array of marked strings.
def lsp_hover_from_result (result : Option Json) : Option String :=
    match result {
        Option.none => Option.none,
        Option.some r =>
            match (rpc_field "contents" r) {
                Option.none => Option.none,
                Option.some contents => lsp_contents_text contents
            }
    }

/// A hover `contents` value as text: the `MarkupContent.value` form, or a bare
/// string, which the protocol also allows.
def lsp_contents_text (contents : Json) : Option String :=
    let j := contents in
    match rpc_field "value" j {
        Option.some v =>
            match Json.get_str v {
                Result.ok t => Option.some t,
                Result.err _ => Option.none
            },
        Option.none =>
            match Json.get_str j {
                Result.ok t => Option.some t,
                Result.err _ => Option.none
            }
    }

// ── One completion item ──────────────────────────────────────────────────

/// A `textDocument/completion` item as the editor wants it.
///
/// `text` IS WHAT GETS INSERTED, not necessarily what is shown. The protocol's
/// `insertText` may differ from `label` (a function offered as `println` with a
/// label of `println!`), and `textEdit.newText` may differ from both, so the
/// insertion string is RESOLVED HERE once rather than at the insertion site.
///
/// `inserting` IS FALSE WHEN THE ITEM CARRIES NO USABLE TEXT. The protocol allows
/// an item that only names a `label` -- the client is meant to insert that -- and
/// one that names nothing at all, which is an item this editor can show but cannot
/// type. Answering `false` lets the box gray it out instead of inserting a blank.
pub struct LspCompletion {
    label : String,
    text : String,
    inserting : Bool,
    /// The protocol's `kind` (1 text ... 14 keyword ... 25 type parameter), passed
    /// through rather than re-encoded, so a reader sees what the server meant.
    kind : I64,
    /// What the server would like said about it (`detail`, else `documentation`'s
    /// text). `""` when it said nothing.
    detail : String
}

/// The row's shown text.
pub def LspCompletion.label_of (c : LspCompletion) : String := c.label

/// What accepting the row inserts.
pub def LspCompletion.text_of (c : LspCompletion) : String := c.text

/// Whether the row can be inserted at all.
pub def LspCompletion.inserting_of (c : LspCompletion) : Bool := c.inserting

/// The protocol's kind number.
pub def LspCompletion.kind_of (c : LspCompletion) : I64 := c.kind

/// The server's detail or documentation text.
pub def LspCompletion.detail_of (c : LspCompletion) : String := c.detail

/// One item, built here so a record literal is never in argument position.
def mk_completion (label : String) (text : String) (inserting : Bool) (kind : I64)
    (detail : String) : LspCompletion :=
    { label := label, text := text, inserting := inserting, kind := kind, detail := detail }

/// `LspCompletion` is two `String`s and three scalars, so a field-wise duplicate is
/// the right duplicate (the reading `Copy Mode` records).
pub instance Copy LspCompletion {
    def copy (c : LspCompletion) : Pair LspCompletion LspCompletion :=
        let one : LspCompletion := mk_completion c.label c.text c.inserting c.kind c.detail in
        let two : LspCompletion := mk_completion c.label c.text c.inserting c.kind c.detail in
        Pair.pair one two
}

/// A `completion` result as the list the box shows.
///
/// TWO SHAPES, BOTH LEGAL. The protocol allows `CompletionItem[]` and a
/// `CompletionList` object (`{ isIncomplete, items }`), and a server picks either.
/// A client that handled one would work against half the servers there are, so both
/// are read here.
///
/// `isIncomplete` IS DELIBERATELY IGNORED. It means "ask again as they keep
/// typing", which tells the editor to re-request rather than to discard what it
/// has -- and this editor re-requests on the next keystroke anyway, so honouring
/// the flag would add a second request per keystroke for no visible difference.
def lsp_completions_from_result (result : Option Json) : List LspCompletion :=
    match result {
        Option.none => List.empty,
        Option.some r => lsp_completion_items r
    }

/// One result value as items: the array form, or the wrapped object form.
def lsp_completion_items (r : Json) : List LspCompletion :=
    let j := r in
    match Json.get_array j {
        Result.ok items => lsp_completion_items_of items,
        Result.err _ =>
            // NOT AN ARRAY, SO TRY THE WRAPPER. A `null` result (a server with
            // nothing to offer) lands here too and answers the empty list, which
            // is the same answer an empty array gives.
            match rpc_field "items" j {
                Option.none => List.empty,
                Option.some items =>
                    match Json.get_array items {
                        Result.ok rows => lsp_completion_items_of rows,
                        Result.err _ => List.empty
                    }
            }
    }

/// Decode each item, keeping only the ones that can be SHOWN -- an item with no
/// label is a row with nothing in it.
#[terminating]
def lsp_completion_items_of (items : List Json) : List LspCompletion :=
    match items {
        List.empty => List.empty,
        List.cons one rest =>
            match lsp_completion_of one {
                Option.none => lsp_completion_items_of rest,
                Option.some c => List.cons c (lsp_completion_items_of rest)
            }
    }

/// One item, or `none` when it has no label to show.
def lsp_completion_of (item : Json) : Option LspCompletion :=
    let j := item in
    match rpc_field "label" j {
        Option.none => Option.none,
        Option.some label_value =>
            match Json.get_str label_value {
                Result.err _ => Option.none,
                Result.ok label => Option.some (lsp_completion_named j label)
            }
    }

/// The item, once its label is known. Split from the label's own match so the
/// fallback chain -- `textEdit.newText`, then `insertText`, then the label -- reads
/// as the order it is.
///
/// THE ORDER IS THE PROTOCOL'S PRIORITY, and it matters: `textEdit` is the newer and
/// more precise form (it can also REPLACE a range), `insertText` is the older one,
/// and the label is the last-resort fallback the spec itself names.
def lsp_completion_named (item : Json) (label : String) : LspCompletion :=
    let j := item in
    let kind : I64 := lsp_completion_kind j in
    let detail : String := lsp_completion_detail j in
    match lsp_completion_new_text j {
        Option.some text => mk_completion label text true kind detail,
        Option.none =>
            match lsp_completion_insert_text j {
                Option.some text => mk_completion label text true kind detail,
                // NO TEXT OF ITS OWN: insert the label, which the spec says is what
                // a client does then. `inserting` stays true because something IS
                // inserted -- the flag is for an item this editor cannot type, and a
                // labelled one always can be.
                Option.none => mk_completion label label true kind detail
            }
    }

/// `textEdit.newText`, when the item carries a `textEdit`.
def lsp_completion_new_text (item : Json) : Option String :=
    match rpc_field "textEdit" item {
        Option.none => Option.none,
        Option.some edit => rpc_string_field "newText" edit
    }

/// `insertText`, when the item carries one.
def lsp_completion_insert_text (item : Json) : Option String :=
    rpc_string_field "insertText" item

/// The item's `kind`, or 0 when it names none. The protocol's kinds are 1..25 and 0
/// is not one of them, so it is an honest "unnamed" rather than a guess.
def lsp_completion_kind (item : Json) : I64 :=
    match rpc_field "kind" item {
        Option.none => 0,
        Option.some k =>
            match Json.get_num_i64 (Json.get_num k) {
                Result.ok n => n,
                Result.err _ => 0
            }
    }

/// The item's `detail`, else its `documentation`'s text, else `""`.
///
/// `documentation` IS A UNION (`string | MarkupContent`), so the markup form is
/// read through `value` -- the same both-shapes handling `lsp_contents_text` gives a
/// hover, and for the same reason.
def lsp_completion_detail (item : Json) : String :=
    // THE ITEM IS READ TWICE (`detail`, then `documentation`) and a `Json` is not
    // `Copy`, so a bare alias carries the reads.
    let j := item in
    match rpc_string_field "detail" j {
        Option.some d => d,
        Option.none => lsp_completion_doc j
    }

/// The `documentation` half of `lsp_completion_detail`.
def lsp_completion_doc (item : Json) : String :=
    match rpc_field "documentation" item {
        Option.none => "",
        Option.some doc =>
            let d := doc in
            match rpc_string_field "value" d {
                Option.some v => v,
                Option.none =>
                    match Json.get_str d {
                        Result.ok s => s,
                        Result.err _ => ""
                    }
            }
    }

/// A key's STRING value, or `none` when the key is absent or not a string.
def rpc_string_field (key : String) (j : Json) : Option String :=
    match rpc_field key j {
        Option.none => Option.none,
        Option.some v =>
            match Json.get_str v {
                Result.ok s => Option.some s,
                Result.err _ => Option.none
            }
    }

/// The session with its completions replaced.
def lsp_set_completions (s : LspSession) (result : Option Json) : LspSession :=
    { s with completions := lsp_completions_from_result result }

// ── Diagnostics ──────────────────────────────────────────────────────────

/// Fold a `publishDiagnostics` body into the session, with WIRE offsets (no
/// rope to convert against yet). `diagnostics_against` re-places them on a
/// document's byte offsets; this is what a session stores.
def lsp_note_diagnostics (s : LspSession) (body : String) : LspSession :=
    let parsed : RpcMessage := rpc_parse body in
    match parsed {
        RpcMessage.notification _ params =>
            match params {
                Option.none => s,
                Option.some p =>
                    match (rpc_field "diagnostics" p) {
                        Option.none => s,
                        Option.some ds =>
                            match Json.get_array ds {
                                Result.err _ => s,
                                Result.ok items =>
                                    { s with diagnostics := lsp_diagnostics_of items }
                            }
                    }
            },
        _ => s
    }

/// The diagnostics a `publishDiagnostics` array names, with wire positions as
/// their byte offsets until a document is supplied.
#[terminating]
def lsp_diagnostics_of (items : List Json) : List LspDiagnostic :=
    match items {
        List.empty => List.empty,
        List.cons one rest =>
            match lsp_diagnostic_of one {
                Option.none => lsp_diagnostics_of rest,
                Option.some d => List.cons d (lsp_diagnostics_of rest)
            }
    }

/// One diagnostic entry, with its START position's wire line/character.
///
/// `item` is an owned parameter read three times, so a BARE alias carries the
/// reads (`let j := item`): the affine rule exempts an unannotated alias from
/// the use count (`view-migration-state.md` rule 3). The fields are still pulled
/// in the order the nesting needs them.
def lsp_diagnostic_of (item : Json) : Option LspDiagnostic :=
    let j := item in
    let sev : I64 := lsp_number_field "severity" j in
    match lsp_message_text j {
        Option.none => Option.none,
        Option.some msg =>
            match rpc_field "range" j {
                Option.none => Option.none,
                Option.some range => lsp_diagnostic_range range sev msg
            }
    }

/// The spans of one diagnostic's `range`, given the severity and message
/// already read. `range` is read once here, so the caller may hand it over
/// unshared.
def lsp_diagnostic_range (range : Json) (sev : I64) (msg : String) : Option LspDiagnostic :=
    let r := range in
    let wire_line : I64 := lsp_number_field "line" (lsp_start_field r) in
    let finish : Json := lsp_end_field r in
    let start : Json := lsp_start_field r in
    let source_line : I64 := wire_line + 1 in
    Option.some
        (LspDiagnostic.mk source_line
            (lsp_number_field "character" start)
            (lsp_number_field "character" finish)
            sev msg)

/// A range's `start` object, or a null when it has none -- the caller then
/// reads 0 from it, which is a zero-width diagnostic at the line's start.
def lsp_start_field (range : Json) : Json :=
    match (rpc_field "start" range) {
        Option.some v => v,
        Option.none => Json.make_null
    }

/// A range's `end` object, or a null (see `lsp_start_field`).
def lsp_end_field (range : Json) : Json :=
    match (rpc_field "end" range) {
        Option.some v => v,
        Option.none => Json.make_null
    }

/// A diagnostic's `message`, or `none` when it is absent.
def lsp_message_text (item : Json) : Option String :=
    match (rpc_field "message" item) {
        Option.none => Option.none,
        Option.some m =>
            match Json.get_str m {
                Result.ok t => Option.some t,
                Result.err _ => Option.none
            }
    }

/// Re-place the session's diagnostics on `rope`'s BYTE offsets, using the
/// document's own line index and the session's negotiated encoding.
///
/// THIS IS WHY THE SESSION REMEMBERS THE ENCODING. `publishDiagnostics` speaks
/// (0-based line, encoding-dependent character); a span the editor underlines
/// is a byte offset in the rope. On an ASCII line the two agree, which is
/// exactly what makes getting this wrong silent until the first non-ASCII
/// character.
///
/// THE DOCUMENT'S TEXT COMES FROM `Rope.to_string`, NOT `Rope.bytes`:
/// `Rope.bytes` answers the buffer's byte COUNT (`I64`), so the first cut of
/// this def built the line index from a number. That is a type error the
/// loaded-module path did not stop at the test's own call site -- it surfaced
/// only as the test binary dying (`driver exited -1`) at the first test that
/// placed a diagnostic, with every earlier test passing. `Rope.to_string` is
/// the O(n) render, which is the right price once per `publishDiagnostics`
/// batch and the wrong one per keystroke -- the same split `cmd_write_buffer`
/// makes for the whole-buffer save.
pub def LspSession.diagnostics_against (s : LspSession) (rope : Rope) : List LspDiagnostic :=
    let text : String := Rope.to_string rope in
    let ix : LineIndex := line_index_of_source text in
    lsp_place_diagnostics s.encoding text ix s.diagnostics

/// Re-place every diagnostic in `ds`.
#[terminating]
def lsp_place_diagnostics (enc : PositionEncoding) (text : String) (ix : LineIndex)
    (ds : List LspDiagnostic) : List LspDiagnostic :=
    let enc2 := enc in
    let ix2 := ix in
    match ds {
        List.empty => List.empty,
        List.cons one rest =>
            List.cons (lsp_place_diagnostic enc2 text ix2 one)
                (lsp_place_diagnostics enc2 text ix2 rest)
    }

/// One diagnostic's byte span: its wire line/characters converted through the
/// document's line index.
///
/// AN UNPLACEABLE DIAGNOSTIC KEEPS ITS LINE AND A ZERO SPAN rather than being
/// dropped: "there is an error on line 3" is still useful when the range does
/// not map, and a dropped one is invisible.
def lsp_place_diagnostic (enc : PositionEncoding) (text : String) (ix : LineIndex)
    (d : LspDiagnostic) : LspDiagnostic :=
    let enc2 := enc in
    let ix2 := ix in
    let d2 := d in
    let wire_line : I64 := LspDiagnostic.line_of d2 - 1 in
    let source_line : I64 := wire_line + 1 in
    match (wire_of_location enc2 ix2 text source_line 0) {
        // AN UNPLACEABLE DIAGNOSTIC IS REBUILT FIELD-WISE RATHER THAN RETURNED.
        // Every field is `I64`/`String`, so naming them here costs nothing.
        Option.none =>
            LspDiagnostic.mk
                (LspDiagnostic.line_of d2)
                (LspDiagnostic.start_of d2)
                (LspDiagnostic.stop_of d2)
                (LspDiagnostic.severity_of d2)
                (LspDiagnostic.message_of d2),
        Option.some _ =>
            lsp_placed d2
                (lsp_offset_at enc2 ix2 text wire_line
                    (LspDiagnostic.start_of d2))
                (lsp_offset_at enc2 ix2 text wire_line
                    (LspDiagnostic.stop_of d2))
    }

/// The placed diagnostic: `d` with its two offsets replaced.
///
/// The placed diagnostic: `d` with its two offsets replaced.
///
/// ONE DESTRUCTURING, not four accessor calls: `d` is a written-type parameter,
/// so its five fields are ordinary locals and the value is read a single time.
/// Four `LspDiagnostic.*_of` reads would be four uses of a binder with no
/// `Copy` instance.
def lsp_placed (d : LspDiagnostic) (lo : I64) (hi : I64) : LspDiagnostic :=
    match d {
        { line, severity, message, .. } =>
            LspDiagnostic.mk line lo hi severity message
    }

/// The byte offset of wire character `character` on 0-based `wire_line`, or
/// `start` when it does not map (a line past the document's end).
def lsp_offset_at (enc : PositionEncoding) (ix : LineIndex) (text : String) (wire_line : I64)
    (character : I64) : I64 :=
    match (offset_of_wire enc ix text (lsp_wire_pos wire_line character)) {
        Option.some off => off,
        Option.none => 0
    }

/// A wire position, built without importing the constructor's helpers.
def lsp_wire_pos (line : I64) (character : I64) : WirePosition :=
    wire_position_mk line character
