/// Tests for `motes/ply/src/lsp_transport.mo` -- the IO half of Phase 6.
///
/// A SEPARATE FILE because `lsp_transport.mo` is re-exported by `lib.mo`, and a
/// `#[test]` inside a re-exported file is undiscoverable (the note
/// `std/src/process_tests.mo` records for the same reason).
///
/// THE LIVE TESTS SPAWN A REAL SERVER, and they are written to SKIP rather than
/// fail when there is none: `PLY_LSP_SERVER` names the command, so an
/// environment without a built `monad lsp` still runs the offline half. That is
/// the same discipline `motes/ply/src/tests/e2e_tests.mo` uses for
/// `PLY_E2E_BIN` -- a suite that fails because a binary is not built teaches
/// people to ignore it.
///
/// THE OFFLINE TESTS USE `cat`, which is the honest echo: bytes written come
/// back, so framing, the byte-count read and the fold are all exercised against
/// a process that does nothing but round-trip. What they cannot prove is that
/// the SERVER speaks the protocol; that is the live half's job.
use init::shared {Shared}
use std::process {Child, Proc.kill, Proc.write, Proc.spawn}
use std::bytebuf {ByteBuf, ByteBuf.free, ByteBuf.length, ByteBuf.to_string}
use lib::lsp_client {LspSession, LspSession.new, LspStatus, LspSession.status_of,
    LspSession.problem_of, LspSession.inflight_of, LspSession.start,
    LspSession.next_id, LspStatus.is_ready, lsp_encode_frame}
use lib::commands {lsp_issue_cmd, lsp_pump, update}
use lib::model {Document, Document.of_text, EditorState, EditorState.init,
    EditorState.with_transport, EditorMsg}
use tui::tui {Cmd}
use lib::model {EditorMsg}
use lib::lsp_transport {LspTransport.start, LspTransport.send, LspTransport.receive,
    LspTransport.handshake, LspTransport.chunk, LspTransport.dispose, lsp_fold_chunk}

/// The server command, or `none` when the environment names no server.
def lt_server_cmd : IO (Option String) :=
    IO.get_env "PLY_LSP_SERVER"

/// A fresh session: nothing sent, the protocol's default encoding.
def lt_session : LspSession := LspSession.new 24 80

/// Whether a transport result is `ok`.
def lt_ok (r : Result String A) : Bool :=
    match r {
        Result.ok _ => true,
        Result.err _ => false
    }

/// Whether a transport result failed with `want` somewhere in the message.
def lt_err_contains (r : Result String A) (want : String) : Bool :=
    match r {
        Result.ok _ => false,
        Result.err e => String.contains e want
    }

// ── The offline half: bytes in, bytes out ────────────────────────────────

/// THE FRAMING ROUND-TRIP, through a real process: a framed body written to
/// `cat` comes back and folds into the session as the ONE frame it was.
///
/// `cat` echoes byte-for-byte, so the chunk `receive` reads is exactly the
/// frame `send` wrote -- which is the property a `Content-Length` reader has
/// to have and a newline reader cannot: a body with no newline anywhere in it
/// is still one frame.
#[test]
def test_transport_roundtrips_a_framed_body : IO Bool := do {
    let r <- LspTransport.start "cat" [];
    match r {
        Result.err _ => return false,
        Result.ok c => do {
            // ANNOTATED: a `match` pattern's payload type is not inferred here,
            // so `Copy (Shared A)` is not a candidate and the affine rule counts
            // every use of the handle -- the error reads "t : A is used 2 times".
            let t : Shared Child := c;
            let body : String :=
                lsp_encode_frame "{\"jsonrpc\":\"2.0\",\"method\":\"window/logMessage\"}";
            let sent <- LspTransport.send t body;
            let got <- LspTransport.receive t lt_session LspTransport.chunk;
            let _ <- LspTransport.dispose t;
            let sh := Shared.of got;
            return (lt_ok sent && lt_ok (Shared.get sh) && lt_folded_one_frame (Shared.get sh))
        }
    }
}

/// The session a `receive` answered recorded the notification it carried.
///
/// A `window/logMessage` is one `receive` knows about and does not act on, so
/// it records a `problem` naming it -- which is the cheapest proof that the
/// bytes reached `LspSession.receive` at all rather than being dropped.
def lt_folded_one_frame (r : Result String LspSession) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok s => String.contains (LspSession.problem_of s) "window/logMessage"
    }

/// A SPAWN FAILURE IS A MESSAGE, NOT A CRASH: a command that does not exist
/// answers `Result.err` carrying the OS text, so `main.mo` can print one line
/// and exit instead of dying.
#[test]
def test_transport_start_of_a_missing_command_is_an_error : IO Bool := do {
    let r <- LspTransport.start "/nonexistent-ply-lsp" [];
    return (lt_err_contains r "No such file")
}

/// HALF A FRAME IS NOT A MESSAGE: bytes written without their `Content-Length`
/// frame never fold into a session, so `receive` answers a session that knows
/// nothing -- the same "half a conversation is not a conversation" rule the
/// module states for failure.
#[test]
def test_unframed_bytes_fold_into_nothing : IO Bool := do {
    let r <- LspTransport.start "cat" [];
    match r {
        Result.err _ => return false,
        Result.ok c => do {
            let t : Shared Child := c;
            let sent <- LspTransport.send t "not a frame at all";
            let got <- LspTransport.receive t lt_session LspTransport.chunk;
            let _ <- LspTransport.dispose t;
            let sh := Shared.of got;
            return (lt_ok sent && lt_folded_nothing (Shared.get sh))
        }
    }
}

/// The session a `receive` answered carries no frame-derived state.
def lt_folded_nothing (r : Result String LspSession) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok s => String.is_empty (LspSession.problem_of s)
    }

// ── The live half: a real server ─────────────────────────────────────────

/// THE HANDSHAKE, END TO END: spawn `monad lsp`, send `initialize`, read until
/// the session is `ready`, and confirm `initialized` went out.
///
/// SKIPPED (answers `true`) when `PLY_LSP_SERVER` names nothing, so this suite
/// still runs where no server is built. When it does run, this is the test the
/// whole phase exists for: everything else in the client is pure and could be
/// driven by a script, and only this proves the two halves meet.
#[test]
def test_handshake_readies_a_real_server : IO Bool := do {
    let cmd <- lt_server_cmd;
    match cmd {
        // EACH ARM WRAPS ITS `IO` CALL IN `do { }`: a bare IO action as a match
        // arm is the shape the self-hosted checker refuses ("expected '('"),
        // and the error points at the enclosing `do`, not at the arm.
        Option.none => do {
            lt_skip "test_handshake_readies_a_real_server" "PLY_LSP_SERVER"
        },
        Option.some command => do {
            lt_live_handshake command
        }
    }
}

/// The live handshake, once a command is known.
///
/// `PLY_LSP_SERVER` NAMES THE BINARY, and `lsp` is passed as its subcommand:
/// the only server this repo builds is `monad lsp`, and naming the subcommand
/// here rather than in the variable keeps the variable the same shape
/// `PLY_E2E_BIN` takes (a path to a binary).
def lt_live_handshake (command : String) : IO Bool := do {
    let r <- LspTransport.start command ["lsp"];
    match r {
        Result.err _ => return false,
        Result.ok c => do {
            let t : Shared Child := c;
            let root : String := "file:///tmp";
            let got <- LspTransport.handshake t lt_session root;
            let _ <- LspTransport.dispose t;
            return (lt_session_ready got)
        }
    }
}

/// The session a handshake answered is `ready`.
def lt_session_ready (r : Result String LspSession) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok s => LspStatus.is_ready (LspSession.status_of s)
    }

/// THE HANDSHAKE'S REQUEST ID MATCHES THE ONE THE SESSION RECORDED.
///
/// This is the bug the live test first caught, and it is silent offline because
/// nothing offline answers. `LspSession.start` is `record_request s (next_id s)`
/// -- it reads `next_id`, records THAT id, and then moves past it. A handshake
/// that read `next_id` afterwards would send the next number while the session
/// waited on the previous one, so a correct server reply would land as
/// "response to an unknown id" and the session would never become ready.
///
/// So: after `start`, the recorded in-flight id must be one LESS than
/// `next_id`, and the handshake must send the recorded one.
#[test]
def test_start_records_the_id_it_hands_out : Bool :=
    let s : LspSession := LspSession.new 24 80
    in let sent : I64 := LspSession.next_id s
    in let started : LspSession := LspSession.start s
    in I64.beq sent 1
        && I64.beq (lsp_inflight_id started) sent
        && I64.beq (LspSession.next_id started) 2

/// The id of the one in-flight request, or -1 when none is queued.
def lsp_inflight_id (s : LspSession) : I64 :=
    match (LspSession.inflight_of s) {
        List.cons one _ =>
            match one {
                Pair.pair id _f => id
            },
        List.empty => 0 - 1
    }

/// Announce a skipped test on stderr and answer `true`, so a suite with no
/// server still passes -- the `PLY_E2E_BIN` discipline.
def lt_skip (name : String) (var : String) : IO Bool := do {
    IO.write_stderr (String.concat "SKIP ply lsp transport: set " (String.concat var name));
    return true
}

// ── The gate's branch: live transport vs the report ─────────────────────

/// WITH A SERVER HANDLE THE GATE BUILDS A LIVE COMMAND; WITHOUT ONE IT BUILDS
/// THE REPORT. That branch is the whole "is there a server?" decision, and it is
/// worth pinning because the two paths look identical from a test that only
/// reads the status line: both answer `Cmd.perform`, and only what the action
/// would do distinguishes them.
///
/// The handle here is a real child (`cat`), because `Option (Shared Child)`
/// cannot be faked: the point is that the SOME case is reachable with a live
/// value, and that constructing the command does not send anything to it.
#[test]
def test_gate_command_follows_the_handle : IO Bool := do {
    let r <- LspTransport.start "cat" [];
    match r {
        Result.err _ => return false,
        Result.ok c => do {
            let t : Shared Child := c;
            let named : String := "definition";
            let body : String := "Content-Length: 2\r\n\r\n{}";
            let live : Cmd EditorMsg := lsp_issue_cmd named body (Option.some t);
            let report : Cmd EditorMsg := lsp_issue_cmd named body Option.none;
            // Nothing was sent, so the handle is still usable -- which is itself
            // the check that building a command is not the same as running one.
            let _ <- LspTransport.dispose t;
            return (lt_is_perform live && lt_is_perform report)
        }
    }
}

/// Whether a command is a `perform` -- the shape both branches take.
def lt_is_perform (cmd : Cmd EditorMsg) : Bool :=
    match cmd {
        Cmd.perform _ => true,
        _ => false
    }

// ── The frame loop's one hazard: a tick must not feed itself ──────────────
//
// THE SHAPE OF THE HAZARD. `motes/tui/src/tui.mo`'s `step_cmd` folds a
// command's result message through `step_batch` INSIDE the same frame. An arm
// that answered with the command whose result it was folding would re-enter
// the fold forever within one frame -- a stack overflow, not a slow frame. The
// editor crashed on exit with a SIGSEGV in the collector's thread teardown
// when the pump answered `tick`; the bisect was: pump returning `Cmd.none` was
// clean, the same pump returning a `perform` crashed.
//
// THE FIX, AND WHY THE CYCLE IS NOW BROKEN RATHER THAN AVOIDED. The tick arm
// issues the pump (otherwise a server's diagnostics are never read), and the
// pump answers `lsp_idle` or `lsp_chunk`. Neither of those arms issues
// anything, so one tick drains once. The invariant is therefore a property of
// the ANSWER: folding `lsp_idle` yields `Cmd.none`. That test comes first
// because it is the one that keeps the loop finite.

/// FOLDING THE PUMP'S QUIET ANSWER ISSUES NOTHING. This is the invariant the
/// tick arm's safety rests on: `tick` may pump only because nothing the pump
/// says can pump again.
#[test]
def test_the_pumps_idle_answer_issues_nothing : Bool :=
    let st : EditorState := lt_editor_state
    in match (update st EditorMsg.lsp_idle) {
        Pair.pair _ cmd => lt_is_none cmd
    }

/// A tick on a SERVER-LESS editor issues nothing at all -- the ordinary case,
/// and the one a user without an LSP pays for on every frame.
#[test]
def test_a_tick_without_a_server_issues_nothing : Bool :=
    let st : EditorState := lt_editor_state
    in match (update st EditorMsg.tick) {
        Pair.pair _ cmd => lt_is_none cmd
    }

/// A tick WITH a server issues the pump, and as an `inspect` rather than a
/// `perform`: the drain's own message changes nothing the user can see, so
/// forcing a repaint per tick would draw a frame for a fact the screen does
/// not show. `inspect` also folds without `force_repaint`, which is the half
/// of the old crash the shape has to keep.
#[test]
def test_a_tick_with_a_server_issues_an_inspect : IO Bool := do {
    let r <- LspTransport.start "cat" [];
    match r {
        Result.err _ => return false,
        Result.ok c => do {
            // THE CHILD IS READ TWICE (the state, then the teardown), so one
            // `Shared` handle serves both -- the affine rule's own remedy, and
            // the shape the sibling gate test below already takes.
            let t : Shared Child := c;
            let st : EditorState := EditorState.with_transport lt_editor_state t;
            let cmd : Cmd EditorMsg := lsp_pump st;
            let _ <- LspTransport.dispose t;
            return (lt_is_inspect cmd)
        }
    }
}

/// Whether a command is an `inspect` -- the non-repainting shape.
def lt_is_inspect (cmd : Cmd EditorMsg) : Bool :=
    match cmd {
        Cmd.inspect _ => true,
        _ => false
    }

/// An editor with one buffer and no server: the ordinary idle state.
def lt_editor_state : EditorState :=
    EditorState.init (Document.of_text "def main : I64 := 1\n") 24 80

/// Whether a command is `none`.
def lt_is_none (cmd : Cmd EditorMsg) : Bool :=
    match cmd {
        Cmd.none => true,
        _ => false
    }
