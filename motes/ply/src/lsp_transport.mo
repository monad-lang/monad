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
use init::shared {Shared}
use std::bytebuf {ByteBuf, ByteBuf.free, ByteBuf.length, ByteBuf.to_string}
use std::process {Child, Proc.kill, Proc.read_bytes, Proc.spawn, Proc.wait, Proc.write}
use std::stream {StreamError}
use lib::lsp_client {LspSession, LspStatus, LspStatus.is_ready, LspSession.feed,
    LspSession.receive, LspSession.start, LspSession.status_of,
    LspSession.next_id, LspSession.initialize_params, lsp_encode_frame}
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
            let t : Shared Child := Shared.of c in
            return (Result.ok t)
    }
}

/// Write one ALREADY-FRAMED body (the bytes `lsp_encode_frame` produced) and
/// flush. A dead peer's EPIPE arrives as `Result.err` here -- that is the
/// signal to stop talking to it, not a reason to tear down silently.
pub def LspTransport.send (t : Shared Child) (body : String)
    : IO (Result String Unit) := do {
    let w <- Proc.write (Shared.get t) body;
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
    let r <- Proc.read_bytes (Shared.get t) max_bytes;
    match r {
        Result.err e => return (Result.err e.message),
        Result.ok buf => do {
            let sh := Shared.of buf;
            let len := ByteBuf.length (Shared.get sh);
            if I64.beq len 0
            then do {
                let _ <- ByteBuf.free buf;
                return (Result.ok s)
            }
            else do {
                let text <- ByteBuf.to_string (Shared.get sh) len;
                let _ <- ByteBuf.free buf;
                return (Result.ok (lsp_fold_chunk s text))
            }
        }
    }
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
    let sh := Shared.of s;
    if LspStatus.is_ready (LspSession.status_of (Shared.get sh))
    then lsp_send_initialized t (Shared.get sh)
    else if I64.lt budget 1
    then return (Result.err "the server did not answer initialize")
    else do {
        let r <- LspTransport.receive t (Shared.get sh) LspTransport.chunk;
        match r {
            Result.err e => return (Result.err e),
            Result.ok next => lsp_await_ready t next (budget - 1)
        }
    }
}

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
    Proc.wait (Shared.get t)

/// Forceful teardown: SIGKILL, then reap, in one call. Idempotent by
/// `Proc.kill`'s own contract, so an error path and a caller's own close may
/// both run.
pub def LspTransport.dispose (t : Shared Child) : IO Unit :=
    Proc.kill (Shared.get t)
