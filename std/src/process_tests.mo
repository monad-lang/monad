/// Tests for `std/src/process.mo`.
///
/// A separate file because `process.mo` is re-exported by `std/src/lib.mo`
/// and therefore seeded ambiently into every module closure, which makes
/// a `#[test]` inside it undiscoverable -- see that file's note. Same
/// reason `path_tests.mo` and `sha256_tests.mo` are separate.
///
/// Same mote, so `Proc.first_quote` stays package-private and is still
/// reachable here -- no API had to be widened to test it.

use std::stream {StreamError, StreamErrorKind}
use std::bytebuf {
    ByteBuf, ByteBuf.free_own, ByteBuf.length_own, ByteBuf.to_string_own,
}

// ─── Tests: shell_quote ───

#[test]
def test_shell_quote_wraps_in_single_quotes : Bool :=
    String.beq (Proc.shell_quote "abc") "'abc'"

#[test]
def test_shell_quote_keeps_a_space_in_one_word : Bool :=
    String.beq (Proc.shell_quote "a b") "'a b'"

#[test]
def test_shell_quote_empty_is_an_empty_word : Bool :=
    String.beq (Proc.shell_quote "") "''"

/// The whole point: an embedded quote closes, escapes, and reopens.
#[test]
def test_shell_quote_escapes_an_embedded_quote : Bool :=
    String.beq (Proc.shell_quote "it's") "'it'\\''s'"

#[test]
def test_shell_quote_escapes_every_quote : Bool :=
    String.beq (Proc.shell_quote "'a'") "''\\''a'\\'''"

#[test]
def test_shell_quote_leaves_a_dollar_sign_alone : Bool :=
    String.beq (Proc.shell_quote "$HOME") "'$HOME'"

#[test]
def test_first_quote_finds_nothing_in_a_plain_word : Bool :=
    match Proc.first_quote "abc" {
        Option.none => true,
        Option.some _ => false
    }

#[test]
def test_first_quote_finds_the_first_of_two : Bool :=
    match Proc.first_quote "ab'c'd" {
        Option.some i => i == 2,
        Option.none => false
    }

// ─── Tests: capture ───

#[test]
def test_capture_returns_status_and_stdout : IO Bool := do {
    let r <- Proc.capture "echo" ["hi"];
    match r { Pair.pair code out => return (code == 0 && String.beq out "hi\n") }
}

/// Exit status and stderr in one assertion, because both are things
/// `exec_cmd` alone cannot give a caller.
#[test]
def test_capture_merges_stderr_and_keeps_the_exit_status : IO Bool := do {
    let r <- Proc.capture "sh" ["-c", "echo e >&2; exit 3"];
    match r { Pair.pair code out => return (code == 3 && String.beq out "e\n") }
}

/// The injection test. `$HOME` must arrive at `echo` as four literal
/// characters; if `Proc.shell_quote` is ever dropped from the argv
/// construction, the shell expands it here and this fails.
#[test]
def test_capture_does_not_expand_a_dollar_sign : IO Bool := do {
    let r <- Proc.capture "echo" ["$HOME"];
    match r { Pair.pair _code out => return (String.beq out "$HOME\n") }
}

/// A word with a quote in it survives the round trip through `sh -c`.
#[test]
def test_capture_passes_an_embedded_quote_through : IO Bool := do {
    let r <- Proc.capture "echo" ["it's"];
    match r { Pair.pair _code out => return (String.beq out "it's\n") }
}

/// A command that does not exist is a nonzero status and a message, not a
/// crash and not an empty string.
#[test]
def test_capture_of_a_missing_command_is_nonzero : IO Bool := do {
    let r <- Proc.capture "monad_no_such_command_exists" [];
    match r { Pair.pair code _out => return (Bool.not (code == 0)) }
}

// ─── Tests: spawn ──────────────────────────────────────────────────────────
//
// The piped-subprocess natives. These spawn real children (`echo`, `cat`,
// `sh`) rather than mocking the pipe, so each one exercises the actual
// fork/exec path on whichever backend runs it. Read assertions route
// through the `pr_*` helpers below for the same reason toolkit's framing
// tests use `fr_*`: one match per helper, so no `#[test]` def nests two
// differently-typed matches -- the recorded self-hosted codegen hazard --
// and a prefixed name that cannot collide with another mote's test
// helpers in the shared whole-program scope.

/// The payload says `expected` -- `Result.ok (Option.some expected)`.
def pr_some_is (o : Option String) (expected : String) : Bool :=
    match o {
        Option.some s => String.beq s expected,
        Option.none => false
    }

def pr_line_is (l : Result StreamError (Option String)) (expected : String) : Bool :=
    match l {
        Result.ok o => pr_some_is o expected,
        Result.err _ => false
    }

/// End of stream: `Result.ok Option.none`, which is a clean end and not
/// an error -- the distinction a protocol loop's termination hangs on.
def pr_none_is (o : Option String) : Bool :=
    match o {
        Option.none => true,
        Option.some _s => false
    }

def pr_is_eof (l : Result StreamError (Option String)) : Bool :=
    match l {
        Result.ok o => pr_none_is o,
        Result.err _ => false
    }

/// A write reports the byte count it accepted.
def pr_wrote (w : Result StreamError I64) (expected : I64) : Bool :=
    match w {
        Result.ok n => I64.beq n expected,
        Result.err _ => false
    }

/// The whole read loop in miniature: one line, then end of stream, then a
/// clean exit. Everything a newline-framed protocol peer does, in order.
#[test]
def test_spawn_echo_reads_a_line_then_eof_then_waits_zero : IO Bool := do {
    let r <- Proc.spawn "echo" ["hi"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let l1 <- Proc.read_line c;
            let l2 <- Proc.read_line c;
            let code <- Proc.wait c;
            return (pr_line_is l1 "hi" && pr_is_eof l2 && code == 0)
        })
    }
}

/// `cat` is the honest roundtrip: what we wrote must come back, and the
/// byte count must be the string's length. `wait` closing stdin first is
/// what lets the child exit at all, so this also pins that ordering.
#[test]
def test_spawn_cat_roundtrips_a_written_line : IO Bool := do {
    let r <- Proc.spawn "cat" [];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let w <- Proc.write c "hello\n";
            let l <- Proc.read_line c;
            let code <- Proc.wait c;
            return (pr_wrote w 6 && pr_line_is l "hello" && code == 0)
        })
    }
}

def pr_kind_is_broken_pipe (k : StreamErrorKind) : Bool :=
    match k {
        StreamErrorKind.broken_pipe => true,
        _ => false
    }

def pr_kind_is_invalid_input (k : StreamErrorKind) : Bool :=
    match k {
        StreamErrorKind.invalid_input => true,
        _ => false
    }

/// A write failed with `broken_pipe` -- the dead peer's EPIPE, the
/// reason a `Proc.write` reports rather than killing this process.
def pr_write_is_broken_pipe (w : Result StreamError I64) : Bool :=
    match w {
        Result.ok _ => false,
        Result.err e => pr_kind_is_broken_pipe e.kind
    }

/// A line read failed at the one-mebibyte bound.
def pr_read_is_invalid_input (l : Result StreamError (Option String)) : Bool :=
    match l {
        Result.ok _ => false,
        Result.err e => pr_kind_is_invalid_input e.kind
    }

/// Writing to a child that has already exited is `broken_pipe`, not the
/// death of THIS process by SIGPIPE -- the compiled runtime ignores
/// SIGPIPE in `main` for exactly this. Reading stdout to its end first is
/// what makes "already exited" deterministic: `true` closes it only by
/// exiting.
#[test]
def test_spawn_write_to_an_exited_child_is_an_error_not_a_signal : IO Bool := do {
    let r <- Proc.spawn "true" [];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let l <- Proc.read_line c;
            let w <- Proc.write c "hello\n";
            let _code <- Proc.wait c;
            return (pr_is_eof l && pr_write_is_broken_pipe w)
        })
    }
}

/// The other half of ignoring SIGPIPE: a child must get the default
/// back. With SIGPIPE still ignored, `yes` would see EPIPE and print
/// "Broken pipe" onto the merged stream instead of dying quietly.
#[test]
def test_capture_child_gets_default_sigpipe : IO Bool := do {
    let r <- Proc.capture "sh" ["-c", "yes | head -n 1"];
    match r { Pair.pair code out => return (code == 0 && String.beq out "y\n") }
}

/// A server's stderr is its log stream, not its protocol stream: "err"
/// must come out of `read_stderr_line` while "out" stays on stdout. If
/// the pipes were merged (as `capture` merges them) this fails -- which
/// is exactly why `capture` cannot back an MCP client.
#[test]
def test_spawn_keeps_stderr_out_of_the_protocol_stream : IO Bool := do {
    let r <- Proc.spawn "sh" ["-c", "echo err >&2; echo out"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let e <- Proc.read_stderr_line c;
            let l <- Proc.read_line c;
            let code <- Proc.wait c;
            return (pr_line_is e "err" && pr_line_is l "out" && code == 0)
        })
    }
}

/// `exec_cmd`'s status convention, reached through the piped path: the
/// child's own exit status, not a signal death.
#[test]
def test_spawn_wait_reports_the_exit_status : IO Bool := do {
    let r <- Proc.spawn "sh" ["-c", "exit 3"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let code <- Proc.wait c;
            return (code == 3)
        })
    }
}

/// `kill` is the whole teardown: it SIGKILLs, reaps, and frees the
/// slot. A `wait` AFTER `kill` therefore does not see a child at all
/// -- its -1 is the freed-slot answer, not a signal-death report (the
/// signal death was already reaped inside `kill` itself). This pins
/// exactly that residual `wait`, because a disposer that calls both is
/// the order old callers used and must keep working.
#[test]
def test_spawn_wait_after_kill_reports_a_freed_slot : IO Bool := do {
    let r <- Proc.spawn "sh" ["-c", "sleep 30"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            Proc.kill c;
            let code <- Proc.wait c;
            return (code == (0 - 1))
        })
    }
}

/// A frame without its newline is a truncated message, not a message:
/// `printf abc` (no newline) must read as end of stream, not "abc". Both
/// backends agree on discarding, and this is the pin that keeps them
/// agreeing.
#[test]
def test_spawn_discards_a_partial_line_at_eof : IO Bool := do {
    let r <- Proc.spawn "sh" ["-c", "printf abc"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let l <- Proc.read_line c;
            let code <- Proc.wait c;
            return (pr_is_eof l && code == 0)
        })
    }
}

/// A spawn that cannot happen is `not_found`, not a native failure -- the
/// caller composes it like every other error.
#[test]
def test_spawn_of_a_missing_command_is_an_error : IO Bool := do {
    let r <- Proc.spawn "monad_no_such_command_exists" [];
    match r {
        Result.err e => return (StreamError.is_not_found e),
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let _code <- Proc.wait c;
            return false
        })
    }
}

/// A line is BOUNDED: 2 MB with no newline at all must fail as
/// `invalid_input` at the one-mebibyte bound, not arrive as a 2 MB
/// "line" -- a peer that withholds its newline is a flood, and the flood
/// must fail, not grow. Both backends carry the same number, and this is
/// the pin that keeps them agreeing.
#[test]
def test_spawn_read_line_is_bounded : IO Bool := do {
    let r <- Proc.spawn "sh" ["-c", "head -c 2000000 /dev/zero | tr '\\0' 'a'"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let l <- Proc.read_line c;
            // The child exits on its own once the pipe closes; the
            // verdict is the read's, so `wait` is cleanup either way.
            let _code <- Proc.wait c;
            return (pr_read_is_invalid_input l)
        })
    }
}

// ─── Tests: kill_group ───

/// A detached `sleep` in its own process group (`set -m`), so the group
/// id is the printed pid.
def detached_sleep : IO I64 := do {
    let r <- Proc.capture "sh" ["-c", "set -m; sleep 30 > /dev/null 2>&1 & echo $!"];
    match r { Pair.pair _ out => return (digits_value (String.to_list (String.trim out)) 0) }
}

/// A decimal digit string's value (the test needs no error path).
#[partial]
def digits_value (bs : List U8) (acc : I64) : I64 :=
    match bs {
        List.empty => acc,
        List.cons b rest => digits_value rest (acc * 10 + U8.to_i64 b - 48),
    }

#[test]
def test_kill_group_ends_a_detached_group : IO Bool := do {
    let pid <- detached_sleep;
    let alive <- Proc.kill_group pid 0;
    let sent <- Proc.kill_group pid Proc.sigterm;
    let _ <- exec_cmd "sleep" ["0.3"];
    let after <- Proc.kill_group pid 0;
    return (pid > 1 && alive && sent && Bool.not after)
}

#[test]
def test_kill_group_refuses_init_and_the_broadcast_ids : IO Bool := do {
    let a <- Proc.kill_group 0 0;
    let b <- Proc.kill_group (0 - 1) 0;
    let c <- Proc.kill_group 1 0;
    return (Bool.not a && Bool.not b && Bool.not c)
}

/// With `quiet_terminal` set, this process's own stderr and an `exec_cmd`
/// child's stdout and stderr land in the file (appended) instead of the
/// terminal; "" restores both, after which nothing more reaches the file.
#[test]
def test_quiet_terminal_takes_stdout_and_stderr : IO Bool := do {
    let path : String := String.concat "/tmp/monad_child_output_" (String.concat (I64.to_string process_id) ".log");
    let _ <- exec_cmd "rm" ["-f", path];
    let set <- Process.quiet_terminal path;
    let rc <- exec_cmd "sh" ["-c", "echo to-out; echo to-err >&2"];
    IO.write_stderr "own-stderr\n";
    let reset <- Process.quiet_terminal "";
    let _ <- exec_cmd "sh" ["-c", "echo after-reset >&2"];
    let got <- IO.read_file (Path.path path);
    let _ <- exec_cmd "rm" ["-f", path];
    let text : String := match got { Result.ok t => t, Result.err _ => "" };
    return (set == 0 && reset == 0 && rc == 0
        && String.contains text "to-out" && String.contains text "to-err"
        && String.contains text "own-stderr" && Bool.not (String.contains text "after-reset"))
}

/// An unopenable path is reported as -errno and changes nothing.
#[test]
def test_quiet_terminal_reports_an_unopenable_path : IO Bool := do {
    let rc <- Process.quiet_terminal "/nonexistent-dir-monad/x.log";
    let reset <- Process.quiet_terminal "";
    return (I64.lt rc 0 && reset == 0)
}

// ─── Tests: byte-count reads (`Proc.read_bytes`) ───
//
// THE PROPERTY THAT MATTERS IS BYTES EXACTLY AS SENT. A newline-framed
// reader is happy with anything that keeps its lines intact, so these
// fixtures deliberately contain the two things a line reader would wreck:
// MANY newlines inside one payload, and a body whose end is NOT a newline.
// Every expected value is derived from the bytes the child was told to
// write, never by re-running a reader.

/// The concatenation of the chunks a byte loop drained, plus how many it
/// took -- so a test can pin both the bytes and that the loop terminated.
#[terminating]
/// Runs `f` with the spawned child. The `Child` annotation is what lets the
/// checker resolve `Copy Child`: a match binder on an unresolved `Result` type
/// would otherwise be an anonymous `A`, where no instance can be found.
def pr_with_child (c : Child) (f : Child -> IO Bool) : IO Bool := f c

#[terminating]
def pr_drain (c : Child) (chunk : I64) (acc : String) (n : I64)
    : IO (Result String (Pair String I64)) := do {
    // The child is read through one handle, and `Child` IS `Copy` (the value is
    // the process handle, so a duplicate costs one word). Reading and recursing
    // are therefore two uses of one binder with a `Copy` instance behind them,
    // which memory-rules M3 admits without a borrow wrapper.
    let r <- Proc.read_bytes (c) chunk;
    match r {
        Result.err e => return (Result.err e.message),
        Result.ok buf => do {
            // THE BUFFER IS THREADED: each `_own` step consumes the handle
            // and returns it, so the length, the text and the free are one
            // chain rather than three reads of one affine binder.
            let p := ByteBuf.length_own buf;
            match p {
                Pair.pair un b => pr_drain_chunk c chunk acc n b (U64.to_i64 un),
            }
        }
    }
}

#[terminating]
def pr_drain_chunk (c : Child) (chunk : I64) (acc : String) (n : I64)
    (b : ByteBuf) (len : I64) : IO (Result String (Pair String I64)) :=
    if I64.beq len 0
    then do {
        let _ := ByteBuf.free_own b;
        return (Result.ok (Pair.pair acc n))
    }
    else pr_drain_text c chunk acc n (ByteBuf.to_string_own b len)

#[terminating]
def pr_drain_text (c : Child) (chunk : I64) (acc : String) (n : I64)
    (p : Pair String ByteBuf) : IO (Result String (Pair String I64)) :=
    match p {
        Pair.pair piece b2 => do {
            let _ := ByteBuf.free_own b2;
            pr_drain c chunk (String.concat acc piece) (n + 1)
        },
    }

/// Whether the drain answered exactly `want`, having taken at least
/// `min_chunks` reads.
def pr_drained (got : Result String (Pair String I64)) (want : String) (min_chunks : I64) : Bool :=
    match got {
        Result.err _ => false,
        Result.ok p =>
            match p {
                Pair.pair text n => String.beq text want && Bool.not (I64.lt n min_chunks)
            }
    }

/// THE WHOLE POINT: a payload with embedded newlines comes back byte-exact,
/// and its END IS NOT A NEWLINE, so nothing was appended to terminate it.
///
/// `printf` rather than `echo` because `echo` appends a newline, which is
/// exactly the byte this test is about not inventing.
#[test]
def test_read_bytes_roundtrips_embedded_newlines_exactly : IO Bool := do {
    let r <- Proc.spawn "printf" ["a\\nb\\nc"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let got <- pr_drain c 4096 "" 0;
            let _ <- Proc.wait c;
            return (pr_drained got "a\nb\nc" 1)
        })
    }
}

/// A frame split across reads still arrives whole: with a one-byte chunk a
/// six-byte body takes six reads, and the concatenation is the same text a
/// single large read gives. This is the case Content-Length framing lives
/// or dies on.
#[test]
def test_read_bytes_survives_a_one_byte_chunk : IO Bool := do {
    let r <- Proc.spawn "printf" ["abcdef"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let got <- pr_drain c 1 "" 0;
            let _ <- Proc.wait c;
            return (pr_drained got "abcdef" 6)
        })
    }
}

/// An exact byte count is honoured: a chunk of 2 over a five-byte body is
/// three reads (2, 2, 1), never one over-long read. A reader that ignored
/// `max_bytes` would still be correct for the text, so the CHUNK COUNT is
/// what pins the bound.
#[test]
def test_read_bytes_honours_the_chunk_bound : IO Bool := do {
    let r <- Proc.spawn "printf" ["abcde"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let got <- pr_drain c 2 "" 0;
            let _ <- Proc.wait c;
            return (pr_drained got "abcde" 3)
        })
    }
}

/// END OF STREAM IS A ZERO-LENGTH BUFFER, NOT AN ERROR: `true` writes
/// nothing, so the very first read must answer `ok` with 0 bytes. A reader
/// that reported EOF as `Result.err` would make every clean shutdown look
/// like a transport failure.
#[test]
def test_read_bytes_at_eof_is_empty_not_an_error : IO Bool := do {
    let r <- Proc.spawn "true" [];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let got <- Proc.read_bytes c 64;
            let code <- Proc.wait c;
            return (pr_read_bytes_is_empty got && I64.beq code 0)
        })
    }
}

/// Whether a length-and-handle pair names a zero-length buffer.
def pr_buf_is_empty (p : Pair U64 ByteBuf) : Bool :=
    match p { Pair.pair un _b => I64.beq (U64.to_i64 un) 0 }

/// Whether a byte read answered `ok` with a zero-length buffer.
def pr_read_bytes_is_empty (r : Result StreamError ByteBuf) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok buf => pr_buf_is_empty (ByteBuf.length_own buf)
    }

/// A BYTE COUNT RATHER THAN A TEXT LENGTH: a multi-byte glyph is three
/// bytes of UTF-8 and one rendered character, so a `length` that counted
/// characters would answer 2 here and split the glyph on the next read.
#[test]
def test_read_bytes_counts_bytes_not_characters : IO Bool := do {
    let r <- Proc.spawn "printf" ["\u{e9}x"];
    match r {
        Result.err _ => return false,
        Result.ok c => pr_with_child c (fn (c : Child) => do {
            let got <- Proc.read_bytes c 1;
            let code <- Proc.wait c;
            return (pr_read_bytes_len_is got 1 && I64.beq code 0)
        })
    }
}

/// Whether a length-and-handle pair names exactly `n` bytes.
def pr_buf_len_is (p : Pair U64 ByteBuf) (n : I64) : Bool :=
    match p { Pair.pair un _b => I64.beq (U64.to_i64 un) n }

/// Whether a byte read answered a buffer of exactly `n` bytes.
def pr_read_bytes_len_is (r : Result StreamError ByteBuf) (n : I64) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok buf => pr_buf_len_is (ByteBuf.length_own buf) n
    }
