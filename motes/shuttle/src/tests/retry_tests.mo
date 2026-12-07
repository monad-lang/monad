/// `Loop.retry_send`'s policy and loop -- the UI-repair pass's retry
/// seam: `retries` total attempts, the sleep as a seam, each retry
/// announced through `emit`, and 4xx-status errors (except 429) NOT
/// worth a resend. The scripted senders count their attempts in a tap
/// file (read-modify-write -- the same no-`IORef` discipline as the
/// dumb loop's cursor), and the sleep is `silent_sleep`, so nothing
/// here waits.
use std::test {Test.write_fixture, Test.read_fixture_or}
use init::transformers {ResultT}
use shuttle::loop {Loop.retry_send}
use shuttle::provider {Provider.stopped_error}
use shuttle::message {Message, Turn, Usage}
use shuttle::message_types {Role, Content, StopReason}
use shuttle::agent {silent_sleep}
use std::process {process_id}
use shuttle::loop {Loop.retry_call}
use shuttle::retry {default_attempts, delay_at, default_backoff_ms}

def pid : String := I64.to_string process_id

def tap_path : String :=
    String.concat "/tmp/shuttle_retry_tap_" (String.concat pid ".txt")

def emit_path : String :=
    String.concat "/tmp/shuttle_retry_emit_" (String.concat pid ".txt")

def read_file_opt (path : String) : IO String :=
    Test.read_fixture_or (Path.path path) ""

def write_text_opt (path : String) (text : String) : IO Unit :=
    do { let _w <- Test.write_fixture (Path.path path) text; return unit }

/// Append one mark: read, concat, write (no truncate-to-append native).
#[partial]
def tap_mark_in (path : String) : IO Unit := do {
    let t <- read_file_opt path;
    let _ <- write_text_opt path (String.concat t "-");
    IO.pure unit
}

def ok_turn : Turn :=
    let message : Message := { role := Role.assistant, content := [Content.text "recovered"] } in
    let usage : Usage := { input_tokens := 1, output_tokens := 1, cached_tokens := 0 } in
    { message := message, usage := usage, stop := StopReason.end_turn }

/// A sender that fails on the first attempt and succeeds on the second
/// (the tap's dash count is its attempt memory).
#[partial]
def fails_once (u : Unit) : ResultT String IO Turn := ResultT.mk (do {
    let _ <- tap_mark_in tap_path;
    let t <- read_file_opt tap_path;
    if String.length t > 1
    then return (Result.ok ok_turn)
    else return (Result.err "openai: HTTP 503: busy")
})

/// A sender that ALWAYS fails with the given error text; marks every attempt.
#[partial]
def always_fail (e : String) (u : Unit) : ResultT String IO Turn := ResultT.mk (do {
    let _ <- tap_mark_in tap_path;
    return (Result.err e)
})

def collect_emit (s : String) : IO Unit :=
    write_text_opt emit_path s

/// One retry run over one error text: the tap's final marks.
#[partial]
def run_and_marks (e : String) (retries : I64) : IO (Pair Bool I64) := do {
    let _ <- write_text_opt tap_path "";
    let r <- ResultT.run (Loop.retry_send (always_fail e) silent_sleep retries 1 0 collect_emit);
    let t <- read_file_opt tap_path;
    let ok : Bool := match r { Result.ok _ => true, Result.err _ => false };
    return (Pair.pair ok (String.length t))
}

#[test]
def test_retry_send_exhausts_attempts : IO Bool := do {
    let p <- run_and_marks "openai: HTTP 503: busy" 3;
    return (match p { Pair.pair ok marks => Bool.not ok && marks == 3 })
}

#[test]
def test_retry_send_recovers_on_second_attempt : IO Bool := do {
    let _ <- write_text_opt tap_path "";
    let r <- ResultT.run (Loop.retry_send fails_once silent_sleep 3 1 0 collect_emit);
    let t <- read_file_opt tap_path;
    return (match r { Result.ok _ => t == "--", Result.err _ => false })
}

#[test]
def test_retry_send_single_attempt_is_no_retry : IO Bool := do {
    let p <- run_and_marks "openai: HTTP 503: busy" 1;
    return (match p { Pair.pair ok marks => Bool.not ok && marks == 1 })
}

#[test]
def test_retry_send_skips_4xx_except_429 : IO Bool := do {
    let p422 <- run_and_marks "openai: HTTP 422: bad request" 3;
    let p429 <- run_and_marks "openai: HTTP 429: rate limited" 3;
    return Bool.and
        (match p422 { Pair.pair ok marks => Bool.not ok && marks == 1 })
        (match p429 { Pair.pair ok marks => Bool.not ok && marks == 3 })
}

#[test]
def test_retry_announces_through_emit : IO Bool := do {
    let p <- run_and_marks "openai: HTTP 503: busy" 2;
    let t <- read_file_opt emit_path;
    return (match p { Pair.pair ok _ => Bool.not ok && String.contains t "retrying (2/2)" })
}
/// A send the stop seam interrupted is never resent: the user asked the
/// turn to end.
#[test]
def test_retry_send_skips_a_stopped_send : IO Bool := do {
    let p <- run_and_marks Provider.stopped_error 3;
    return (match p { Pair.pair ok marks => Bool.not ok && marks == 1 })
}

// ── the non-loop path: a TIMEOUT is retried ───────────────────────────────
//
// The two provider calls outside the turn loop (context compaction's summary,
// the auto-mode classifier) had no retry budget, so a `request timed out` was
// reported as a compaction failure and, worse, as an absent safety verdict.
// `Loop.retry_call` is the shared helper they now both use, and the error text
// below is the transport's OWN spelling (`Client.timeout_error` in moose:
// `"request timed out after 30000 ms"`), not a marker invented for the test.

/// Counts attempts in the tap and always fails with `e`.
#[partial]
def counted_fail (path : String) (e : String) (u : Unit) : IO (Result String String) := do {
    let _ <- mark_in path;
    return (Result.err e)
}

/// Fails with `e` the first time, succeeds (`"ok"`) afterwards. The tap is the
/// attempt memory, so the second call sees one mark and takes the other branch.
#[partial]
def fail_then_ok (path : String) (e : String) (u : Unit) : IO (Result String String) := do {
    let _ <- mark_in path;
    let t <- read_file_opt path;
    if String.length t > 1
    then return (Result.ok "ok")
    else return (Result.err e)
}

/// A sleep seam that RECORDS each requested wait, so a test can assert the
/// backoff happened and how big it was without waiting for it.
def record_sleep (path : String) (ms : I64) : IO Unit := do {
    let t <- read_file_opt path;
    let _ <- write_text_opt path (String.concat t (String.concat (I64.to_string ms) ","));
    IO.pure unit
}

#[partial]
def mark_in (path : String) : IO Unit := do {
    let t <- read_file_opt path;
    let _ <- write_text_opt path (String.concat t "-");
    IO.pure unit
}

/// The silent sleep seam: `retry_call`'s is `I64 -> IO Unit`, so the parameter
/// is the wait, not `Unit` (passing a `Unit ->` function here is what the
/// checker reports as `expected I64, found Unit`).
def sleeper (ms : I64) : IO Unit := IO.pure unit

/// Marks made by one `retry_call` run over `send`, plus whether it ended ok.
#[partial]
def call_marks (send : Unit -> IO (Result String String)) (attempts : I64) : IO (Pair Bool I64) := do {
    let _ <- write_text_opt tap_path "";
    let r <- Loop.retry_call send sleeper attempts;
    let t <- read_file_opt tap_path;
    let ok : Bool := match r { Result.ok _ => true, Result.err _ => false };
    return (Pair.pair ok (String.length t))
}

/// THE case this exists for: a request that timed out is a transient failure
/// and is resent, and the retry's success is the result the caller sees.
#[test]
def test_a_timeout_is_retried : IO Bool := do {
    let timeout : String := "request timed out after 30000 ms";
    let _ <- write_text_opt tap_path "";
    let r <- Loop.retry_call (fail_then_ok tap_path timeout) sleeper default_attempts;
    let t <- read_file_opt tap_path;
    return (match r {
        Result.ok v => Bool.and (String.beq v "ok") (t == "--"),
        Result.err _ => false,
    })
}

/// A timeout that never clears uses the whole budget and reports the timeout
/// itself -- not a generic "failed", so the user learns what actually happened.
#[test]
def test_a_persistent_timeout_exhausts_the_budget : IO Bool := do {
    let timeout : String := "request timed out after 30000 ms";
    let _ <- write_text_opt tap_path "";
    let r <- Loop.retry_call (counted_fail tap_path timeout) sleeper default_attempts;
    let t <- read_file_opt tap_path;
    let exhausted : Bool := String.length t == default_attempts;
    let names_timeout : Bool := match r {
        Result.err e => String.contains e "timed out",
        Result.ok _ => false,
    };
    return (Bool.and exhausted names_timeout)
}

/// The classification is shared with the turn loop, so the non-loop path must
/// agree with it: a 4xx (other than 429) is NOT resent, a stopped send is not,
/// and a 429 IS.
#[test]
def test_retry_call_applies_the_loop_classification : IO Bool := do {
    let p422 <- call_marks (counted_fail tap_path "openai: HTTP 422: bad request") default_attempts;
    let p429 <- call_marks (counted_fail tap_path "openai: HTTP 429: rate limited") default_attempts;
    let stop <- call_marks (counted_fail tap_path Provider.stopped_error) default_attempts;
    return Bool.and
        (match p422 { Pair.pair ok m => Bool.not ok && m == 1 })
        (Bool.and
            (match p429 { Pair.pair ok m => Bool.not ok && m == default_attempts })
            (match stop { Pair.pair ok m => Bool.not ok && m == 1 }))
}

/// The backoff is linear and grows by one step per attempt: 2 s, then 4 s, then
/// 6 s. Asserted through the recording sleep, so it costs nothing to run.
#[test]
def test_the_backoff_grows_by_one_step : IO Bool := do {
    // Both files, not just the tap: `emit_path` is shared with the emit test
    // above and nothing truncates it, so a stale wait list would make this
    // assert against another test's marks.
    let _ <- write_text_opt tap_path "";
    let _ <- write_text_opt emit_path "";
    let send : Unit -> IO (Result String String) := counted_fail tap_path "request timed out after 30000 ms";
    let sl : I64 -> IO Unit := record_sleep emit_path;
    let _ <- Loop.retry_call send sl 3;
    let waits <- read_file_opt emit_path;
    // 2 s then 4 s, each followed by the separator `record_sleep` appends.
    let want1 : String := String.concat (I64.to_string (delay_at default_backoff_ms 1)) ",";
    let want2 : String := String.concat want1 (String.concat (I64.to_string (delay_at default_backoff_ms 2)) ",");
    return (String.beq waits want2)
}

/// One attempt means no retry at all -- the budget is TOTAL attempts, so a
/// caller that wants the old no-retry behaviour asks for 1 and gets it.
#[test]
def test_one_attempt_is_no_retry : IO Bool := do {
    let p <- call_marks (counted_fail tap_path "request timed out after 30000 ms") 1;
    return (match p { Pair.pair ok m => Bool.not ok && m == 1 })
}
