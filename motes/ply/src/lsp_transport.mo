/// Ply's LSP transport: a real server over a piped `Child` (code-editor.md
/// Phase 6's last piece).
///
/// THIS FILE IS THE IO HALF `lsp_client.mo` DELIBERATELY LEFT OUT. That module
/// takes BYTES and answers VALUES, which is what let its whole state machine
/// be pinned without a process. This one owns the process: `Proc.spawn` starts
/// the server, `Proc.write` carries a frame out, `Proc.read_bytes` brings
/// bytes in, and `LspSession.feed` turns those bytes into session state. The
/// division is the one `motes/mcp_client/src/stdio.mo` already draws -- and so
/// is the reason a `Child` lives HERE rather than in the session.
///
/// WHY THE CHILD IS NOT IN `LspSession` (OR `EditorState`). Both of those are
/// `Copy` value records: duplicating one is a field-wise copy, which is sound
/// precisely because every field is an immutable value. A `Child` is the
/// opposite -- a live descriptor that must be spawned once and torn down once
/// -- so a field-wise duplicate would hand two editors the same pipe and leave
/// one of them reading the other's bytes. It stays in this module, and callers
/// hold a `Shared Child` (the handle is `Copy`; the payload is borrowed),
/// which is also how `proc_stream_fd`'s one-call-per-view rule is respected.
///
/// FAILURE IS TEARDOWN, as in `mcp_client`: a transport that hit an error is
/// not worth continuing, because half a conversation is not a conversation.
/// `dispose` is idempotent (`Proc.kill`'s own contract), so the error paths
/// and a caller's own close may both run.
///
/// THE READ IS BLOCKING AND UNTIMED. `Proc.read_bytes` waits for input, so a
/// server that never answers hangs the call -- accepted here for a trusted,
/// single-flight client, and the same trade-off `mcp_client` records. The
/// poll/timeout read exists (`stream_poll`, `stream_set_timeout`) and is the
/// named follow-up once a server's silence needs to become a status line
/// rather than a hang.
use init::view {View, View.clone}
use init::shared {Shared}
use std::bytebuf {
    ByteBuf, ByteBuf.free_own, ByteBuf.length_own, ByteBuf.to_string_own,
}
use std::process {Child, Proc.kill, Proc.read_bytes, Proc.read_ready, Proc.spawn,
    Proc.wait, Proc.write}
use std::stream {StreamError}
use lib::lsp_client {LspSession, LspStatus, LspStatus.is_ready, LspSession.feed,
    LspSession.receive, LspSession.start, LspSession.status_of,
    LspSession.next_id, LspSession.initialize_params, LspSession.did_open_params,
    LspSession.did_change_params, lsp_encode_frame}
use toolkit::jsonrpc {rpc_encode_request, rpc_encode_notification}
use json::json {Json}

// ── The transport handle ─────────────────────────────────────────────────
//
// A running server IS a `Shared Child`: that is the handle every operation
// below takes, spelled out rather than aliased (Monad has no type alias).
//
// IT IS NOT A STRUCT HOLDING A CHILD, and not a field on `LspSession`. A
// `Child` must be spawned once and torn down once, so it cannot live in a
// `Copy` record -- and a struct wrapper does not help either: reading a field
// off a `Shared` view yields a SUB-VIEW, and a view may not be returned or
// stored (`Shared`'s own contract). Passing the `Shared Child` whole is what
// both the affine rule and the borrow rule accept, and it is the shape
// `std/src/process_tests.mo`'s byte loop already uses.
//
// Everything else about the conversation is `LspSession`'s, which this module
// never stores -- so a transport cannot disagree with the session it carries.

/// The frame chunk size: one mebibyte, `Proc.max_line`'s own bound. A frame
/// bigger than this arrives over several reads, which is exactly what a
/// byte-count reader is for; the size is a chunk, not a limit on a message.
pub def LspTransport.chunk : I64 := 1048576

/// How many reads one `handshake` may take before giving up. A server answers
/// `initialize` in one frame, so a handful is generous; the bound exists so a
/// silent server becomes an error instead of an infinite loop.
pub def LspTransport.handshake_reads : I64 := 64

/// Spawn the server. `Result.err` carries the OS message when the command
/// could not run -- nothing is killed or reaped on that path, because there is
/// nothing yet to kill.
pub def LspTransport.start (cmd : String) (args : List String)
    : IO (Result String (Shared Child)) := do {
    let r <- Proc.spawn cmd args;
    match r {
        Result.err e => return (Result.err e.message),
        // Annotated: a `Shared.of` in argument position is the recorded
        // two-host hazard, and the handle's lifetime must outlive the loop.
        Result.ok c =>
            let t := Shared.of c in
            return (Result.ok t)
    }
}

/// Write one ALREADY-FRAMED body (the bytes `lsp_encode_frame` produced) and
/// flush. A dead peer's EPIPE arrives as `Result.err` here -- that is the
/// signal to stop talking to it, not a reason to tear down silently.
pub def LspTransport.send (t : Shared Child) (body : String)
    : IO (Result String Unit) := do {
    let w <- Shared.with_view t (fn v => Proc.write (View.clone v) body);
    match w {
        Result.err e => return (Result.err e.message),
        Result.ok _n => return (Result.ok unit)
    }
}

// ── The read side ────────────────────────────────────────────────────────

/// One read: up to `LspTransport.chunk` bytes, folded into `s`.
///
/// THE SESSION IS SHARED, not matched twice: `LspSession` is `Copy`, but this
/// def both reads it for the fold and returns the folded one, which is two
/// uses of one binder -- `Shared` is the remedy the affine rule names, and it
/// is also what lets the empty-buffer answer return the session untouched
/// without a second read of it.
///
/// AN EMPTY READ IS END OF STREAM, and is reported as `ok` with the session
/// unchanged: `Stream.read`'s own contract (a zero-length buffer is EOF, never
/// an error). A caller distinguishes "the server went away" from "no bytes yet"
/// by the fact that this read BLOCKS -- there is no "no bytes yet" answer.
pub def LspTransport.receive (t : Shared Child) (s : LspSession) (max_bytes : I64)
    : IO (Result String LspSession) := do {
    let r <- Shared.with_view t (fn v => Proc.read_bytes (View.clone v) max_bytes);
    match r {
        Result.err e => return (Result.err e.message),
        Result.ok buf => lsp_receive_buf s buf
    }
}

def lsp_receive_buf (s : LspSession) (buf : ByteBuf) : IO (Result String LspSession) :=
    match ByteBuf.length_own buf {
        Pair.pair un b => lsp_receive_len s b (U64.to_i64 un),
    }

def lsp_receive_len (s : LspSession) (b : ByteBuf) (len : I64) : IO (Result String LspSession) :=
    if I64.beq len 0
    then do { let _ := ByteBuf.free_own b; return (Result.ok s) }
    else lsp_receive_text s (ByteBuf.to_string_own b len)

def lsp_receive_text (s : LspSession) (p : Pair String ByteBuf) : IO (Result String LspSession) :=
    match p {
        Pair.pair text b2 => do {
            let _ := ByteBuf.free_own b2;
            return (Result.ok (lsp_fold_chunk s text))
        },
    }

def lsp_read_buf (buf : ByteBuf) : IO (Result String String) :=
    match ByteBuf.length_own buf {
        Pair.pair un b => lsp_read_len b (U64.to_i64 un),
    }

def lsp_read_len (b : ByteBuf) (len : I64) : IO (Result String String) :=
    if I64.beq len 0
    then do { let _ := ByteBuf.free_own b; return (Result.ok "") }
    else lsp_read_text (ByteBuf.to_string_own b len)

def lsp_read_text (p : Pair String ByteBuf) : IO (Result String String) :=
    match p {
        Pair.pair text b2 => do {
            let _ := ByteBuf.free_own b2;
            return (Result.ok text)
        },
    }

/// Every complete frame a chunk carried, folded into the session in order.
///
/// `LspSession.feed` splits the bytes; `LspSession.receive` is what actually
/// changes the session, so the two are composed here rather than in the client
/// module -- `feed` owns framing and `receive` owns meaning, and neither
/// should learn the other's job.
#[terminating]
def lsp_fold_chunk (s : LspSession) (text : String) : LspSession :=
    match LspSession.feed s text {
        Pair.pair after bodies => lsp_fold_bodies after bodies
    }

#[terminating]
def lsp_fold_bodies (s : LspSession) (bodies : List String) : LspSession :=
    match bodies {
        List.empty => s,
        List.cons one rest => lsp_fold_bodies (LspSession.receive s one) rest
    }

/// ONE RAW CHUNK of the child's stdout, as text -- no framing applied.
///
/// THIS IS THE EDITOR'S READ. `receive` folds bytes into a session it was
/// handed, which is right for a caller that OWNS the session (the handshake) and
/// wrong for a frame loop, where the live session is in the pure state and the
/// IO half must not hold a second copy of it. Returning the text lets the pure
/// side fold it with `LspSession.feed`, which splits however many frames arrived
/// -- one, several, or half of one, and the remainder is kept in the session.
///
/// A ZERO-LENGTH CHUNK IS END OF STREAM (`Stream.read`'s contract), reported as
/// `ok ""` so a caller can tell "the server exited" from "a read failed".
pub def LspTransport.read_chunk (t : Shared Child) (max_bytes : I64)
    : IO (Result String String) := do {
    let r <- Shared.with_view t (fn v => Proc.read_bytes (View.clone v) max_bytes);
    match r {
        Result.err e => return (Result.err e.message),
        Result.ok buf => lsp_read_buf buf
    }
}

/// Is there bytes to read RIGHT NOW? `ok true` ready, `ok false` nothing yet.
///
/// THIS IS WHY THE READ IS NOT A HANG. `LspTransport.receive` uses
/// `Proc.read_bytes`, which BLOCKS until a byte or EOF arrives -- correct for
/// the handshake (a reply is owed) and wrong for the editor's frame loop, where a
/// server that has nothing to say must not stop the screen from repainting. So
/// the loop asks this first, with a zero timeout, and only reads when the answer
/// is yes.
///
/// It borrows the child's stdout view for ONE poll, which is the same
/// derive-a-view-per-call rule every `Proc` wrapper follows.
pub def LspTransport.ready (t : Shared Child) : IO (Result String Bool) := do {
    let r <- Shared.with_view t (fn v => Proc.read_ready (View.clone v) lsp_poll_now);
    match r {
        Result.err e => return (Result.err e.message),
        Result.ok b => return (Result.ok b)
    }
}

/// `FdStream.poll`'s timeout for "do not wait": the loop is asking a question,
/// not waiting for an answer.
def lsp_poll_now : I64 := 0

// ── The handshake ────────────────────────────────────────────────────────

/// Start the conversation: send `initialize` and read until the session is
/// `ready`, then send `initialized`.
///
/// THE HANDSHAKE IS AN EXCHANGE, NOT A TRANSITION, which is why it lives in
/// the IO half. `LspSession.start` can record `initialize` as in flight and
/// move the status to `initializing`, but it cannot wait for the answer --
/// waiting needs bytes, and bytes need the process. So this def sends, reads
/// until `ready`, and only then answers `initialized`.
///
/// A SERVER THAT ANSWERS WITH SOMETHING ELSE FIRST IS FINE: the read is the
/// same loop a navigation request uses, so a `window/logMessage` notification
/// before the `initialize` response folds harmlessly through `receive`.
///
/// `initialized` IS SENT AFTER THE RESPONSE, never before: the protocol's
/// ordering is what tells a server it may now serve requests, and a client
/// that announced readiness early would get notifications for a workspace the
/// server had not finished loading.
pub def LspTransport.handshake (t : Shared Child) (s : LspSession) (root_uri : String)
    : IO (Result String LspSession) := do {
    // THE ID IS READ BEFORE `start` SPENDS IT. `LspSession.start` is
    // `record_request s (next_id s) initialize`, so it records the id it read
    // and THEN moves `next_id` past it. Reading `next_id` afterwards therefore
    // sends the FOLLOWING number while the session waits on the previous one,
    // and the server's correct reply lands as "response to an unknown id" --
    // the session never becomes ready. Reading it first keeps the id this def
    // sends equal to the id the session recorded, which is the whole contract
    // `record_request` exists to hold.
    let next : I64 := LspSession.next_id s;
    let started : LspSession := LspSession.start s;
    let body : String :=
        lsp_encode_frame
            (rpc_encode_request (Json.make_num_int next)
                "initialize" (LspSession.initialize_params started root_uri));
    let sent <- LspTransport.send t body;
    match sent {
        Result.err e => return (Result.err e),
        Result.ok _u => lsp_await_ready t started LspTransport.handshake_reads
    }
}

/// Read until the session reports `ready`, or give up after `budget` reads.
///
/// THE STATUS IS READ THROUGH `Shared` and the loop carries the session by
/// value: `LspSession` is `Copy`, but a def that inspected the status and then
/// returned the same value would use its binder twice.
#[terminating]
def lsp_await_ready (t : Shared Child) (s : LspSession) (budget : I64)
    : IO (Result String LspSession) := do {
    let sh := s;
    if LspStatus.is_ready (LspSession.status_of (sh))
    then lsp_send_initialized t (sh)
    else if I64.lt budget 1
    then return (Result.err "the server did not answer initialize")
    else do {
        let r <- LspTransport.receive t (sh) LspTransport.chunk;
        match r {
            Result.err e => return (Result.err e),
            Result.ok next => lsp_await_ready t next (budget - 1)
        }
    }
}

/// Tell the server a buffer exists (`textDocument/didOpen`).
///
/// WITHOUT THIS A HANDSHAKEN SERVER HAS NO BUFFER, and so reports nothing:
/// every server's diagnostics, definition and hover answers are keyed on a
/// document it was TOLD about, and the protocol has no "read the file
/// yourself" path. That is why the painting path being finished was not the
/// same as a squiggle appearing -- there was nothing for the server to have an
/// opinion about.
///
/// IT IS A NOTIFICATION, so there is no reply to wait for: the answer arrives
/// later as a `publishDiagnostics` notification on the same stream, which
/// `LspTransport.receive` will fold when the editor next reads.
pub def LspTransport.did_open (t : Shared Child) (s : LspSession) (uri : String)
    (language_id : String) (text : String) : IO (Result String Unit) := do {
    let params : Json := LspSession.did_open_params s uri language_id text;
    LspTransport.notify t "textDocument/didOpen" params
}

/// Tell the server a buffer CHANGED (`textDocument/didChange`), full sync.
///
/// NO SESSION PARAMETER, because `did_change_params` reads none: the params are
/// a pure function of the uri, the text and the version. Taking one anyway would
/// compile and imply the session mattered.
pub def LspTransport.did_change (t : Shared Child) (uri : String)
    (text : String) (version : I64) : IO (Result String Unit) := do {
    let params : Json := LspSession.did_change_params (LspSession.new 24 80) uri text version;
    LspTransport.notify t "textDocument/didChange" params
}

/// Tell the server a buffer is GONE (`textDocument/didClose`).
///
/// THE OTHER HALF OF `did_open`, and the reason the lifecycle tracks announcements
/// at all: a server left believing in a closed buffer keeps publishing diagnostics
/// for a document the editor no longer has, and `workspace/symbol`-style answers
/// keep naming it. The notification carries only the URI -- a close has no content
/// to send.
pub def LspTransport.did_close (t : Shared Child) (s : LspSession) (uri : String)
    : IO (Result String Unit) := do {
    let params : Json := LspSession.did_close_params s uri;
    LspTransport.notify t "textDocument/didClose" params
}

/// One framed notification out: no id, so no reply is expected.
pub def LspTransport.notify (t : Shared Child) (method : String) (params : Json)
    : IO (Result String Unit) :=
    LspTransport.send t (lsp_encode_frame (rpc_encode_notification method params))

/// The `initialized` notification, once the session is `ready`.
def lsp_send_initialized (t : Shared Child) (s : LspSession)
    : IO (Result String LspSession) := do {
    let body : String := lsp_encode_frame (rpc_encode_notification "initialized" Json.make_null);
    let sent <- LspTransport.send t body;
    match sent {
        Result.err e => return (Result.err e),
        Result.ok _u => return (Result.ok s)
    }
}

// ── Teardown ─────────────────────────────────────────────────────────────

/// Clean teardown: close the pipes, reap the child, and answer its exit status.
pub def LspTransport.close (t : Shared Child) : IO I64 :=
    Shared.with_view t (fn v => Proc.wait (View.clone v))

/// Forceful teardown: SIGKILL, then reap, in one call. Idempotent by
/// `Proc.kill`'s own contract, so an error path and a caller's own close may
/// both run.
pub def LspTransport.dispose (t : Shared Child) : IO Unit :=
    Shared.with_view t (fn v => Proc.kill (View.clone v))
