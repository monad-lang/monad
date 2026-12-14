// OS-specific I/O: console output, the filesystem, and TCP networking.
// The `IO` type itself lives in init/io.mo (pure, portable); everything
// here is a genuine side effect, hence std/. See AGENTS.md's "init vs
// std" section.

// Qualified (not bare `use path {...}`) deliberately: the Rust
// reference's module loader registers std/*.mo siblings under their
// full `std.<name>` path (to avoid colliding with init/io.mo's own
// bare `io`), and has no base-dir-relative fallback the way the
// self-hosted loader does -- a bare `use path {...}` here resolves
// fine self-hosted but fails "module not found: path" under `cargo
// run`. Qualified works identically on both sides.
use lib::path {Path}
#[cfg {feature := "buf"}]
use std::buf {Buf}
use sys::sys {Stat, Stat.is_dir, Stat.size, Sys.getenv, Sys.list_dir, Sys.stat}
use sys::errno {SysError}
use lib::bytebuf {
    ByteBuf, ByteBuf.alloc, ByteBuf.copy_into, ByteBuf.free, ByteBuf.length,
    ByteBuf.of_list, ByteBuf.of_string, ByteBuf.to_list, ByteBuf.to_string,
}
use lib::stream {
    Stream, FdStream, FdStream.open_file, FdStream.read_line_bounded,
    FdStream.read_mode, FdStream.seek, FdStream.seek_end, FdStream.seek_start,
    FdStream.stderr, FdStream.stdin, FdStream.stdout,
    FdStream.write_mode, PartialLinePolicy, StreamError, stream_result,
}

/// Write `s` and a newline to stdout (buffered; see `IO.flush_stdout`).
pub def IO.println (s : String) : IO Unit := IO.write_to FdStream.stdout (String.concat s "\n")

// ── Whole files ─────────────────────────────────────────────────────────
// Built on `std/stream.mo`: open, a chunked read or one write, close.
// Every failure is a `Result.err` -- a missing file is `not_found`,
// never an empty string -- and the caller decides what absence means.

/// Bytes asked for per `Stream.read` while reading a whole file.
def IO.read_chunk_size : I64 := 65536

/// Create or truncate `path` and write `content` to it. A missing parent
/// directory is `not_found`; it is not created.
pub def IO.write_file (path : Path) (content : String) : IO (Result StreamError Unit) := do {
    let opened <- FdStream.open_file path FdStream.write_mode;
    IO.write_opened opened content
}

/// Write raw bytes to `path`, truncating it. The byte counterpart of
/// `IO.write_file`; no decoding is involved.
pub def IO.write_file_bytes (path : Path) (bytes : List U8) : IO (Result StreamError Unit) := do {
    let opened <- FdStream.open_file path FdStream.write_mode;
    IO.write_bytes_opened opened bytes
}

def IO.write_bytes_opened (opened : Result StreamError FdStream) (bytes : List U8) : IO (Result StreamError Unit) :=
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => IO.write_bytes_all (s) bytes
    }

/// Written, then closed: ONE use of `s` per statement. A `FdStream` is affine
/// and has no `Copy`, so "write, then close" must not mention the same binder
/// twice in a way the rule counts as two owners -- `Stream.write` does not
/// consume, so the handle is named once here and closed once after.
def IO.write_bytes_all (s : FdStream) (bytes : List U8) : IO (Result StreamError Unit) := do {
    let buf <- ByteBuf.of_list bytes;
    let r <- Stream.write s buf;
    let _ <- ByteBuf.free buf;
    let _ <- Stream.close s;
    return (IO.written r)
}

def IO.write_opened (opened : Result StreamError FdStream) (content : String) : IO (Result StreamError Unit) :=
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => IO.write_all (s) content
    }

def IO.write_all (s : FdStream) (content : String) : IO (Result StreamError Unit) := do {
    let buf <- ByteBuf.of_string content;
    let r <- Stream.write s buf;
    let _ <- ByteBuf.free buf;
    let _ <- Stream.close s;
    return (IO.written r)
}

def IO.written (r : Result StreamError I64) : Result StreamError Unit :=
    match r {
        Result.err e => Result.err e,
        Result.ok _ => Result.ok Unit.unit
    }

/// The whole file at `path` as text; a missing file is `not_found`.
///
/// The chunks are gathered into ONE buffer and decoded once: decoding
/// each 64 KiB chunk on its own would split a multi-byte character that
/// straddles a chunk boundary, which the interpreter's lossy UTF-8
/// decode turns into U+FFFD.
pub def IO.read_file (path : Path) : IO (Result StreamError String) := do {
    let opened <- FdStream.open_file path FdStream.read_mode;
    IO.read_opened opened
}

/// The whole file at `path` as a flat `Buf U8` -- what a binary parser reads
/// (`parsec::input.Bytes`). Chunks are gathered into one buffer exactly as
/// `IO.read_file` does, then converted once; a single-chunk file converts
/// without the gather.
///
/// Gated on the `buf` feature: `Buf.of_bytebuf` is a new native, so the
/// compiler-source surface cannot call it until a nightly carries it
/// (`bootstrap/next-features.txt`).
#[cfg {feature := "buf"}]
pub def IO.read_file_buf (path : Path) : IO (Result StreamError (Buf U8)) := do {
    let opened <- FdStream.open_file path FdStream.read_mode;
    IO.read_buf_opened opened
}

#[cfg {feature := "buf"}]
def IO.read_buf_opened (opened : Result StreamError FdStream) : IO (Result StreamError (Buf U8)) :=
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => IO.read_buf_all (s)
    }

#[cfg {feature := "buf"}]
def IO.read_buf_all (s : FdStream) : IO (Result StreamError (Buf U8)) := do {
    let chunks <- IO.read_chunks s List.empty;
    let _ <- Stream.close (s);
    IO.read_buf_joined chunks
}

#[cfg {feature := "buf"}]
def IO.read_buf_joined (chunks : Result StreamError (List ByteBuf)) : IO (Result StreamError (Buf U8)) :=
    match chunks {
        Result.err e => IO.pure (Result.err e),
        Result.ok bufs => IO.read_buf_chunks bufs
    }

#[cfg {feature := "buf"}]
def IO.read_buf_chunks (bufs : List ByteBuf) : IO (Result StreamError (Buf U8)) :=
    match bufs {
        List.empty => IO.read_buf_empty,
        List.cons one rest =>
            match rest {
                List.empty => IO.read_buf_one one,
                List.cons _ _ => IO.read_buf_gathered (List.cons one rest)
            }
    }

#[cfg {feature := "buf"}]
def IO.read_buf_empty : IO (Result StreamError (Buf U8)) := do {
    let b <- Buf.of_list List.empty;
    return (Result.ok b)
}

#[cfg {feature := "buf"}]
def IO.read_buf_one (b : ByteBuf) : IO (Result StreamError (Buf U8)) := do {
    let flat <- Buf.of_bytebuf b;
    return (Result.ok flat)
}

#[cfg {feature := "buf"}]
def IO.read_buf_gathered (bufs : List ByteBuf) : IO (Result StreamError (Buf U8)) := do {
    let dst <- ByteBuf.alloc (IO.total_length (bufs));
    let dst2 <- IO.copy_chunks dst 0 bufs;
    let flat <- Buf.of_bytebuf dst2;
    return (Result.ok flat)
}

/// The whole file at `path` as raw bytes; a missing file is `not_found`.
/// Unlike `IO.read_file`, this never decodes, so NUL bytes and arbitrary
/// binary content survive. One chunk is returned directly; several are
/// copied into one buffer first.
pub def IO.read_file_bytes (path : Path) : IO (Result StreamError (List U8)) := do {
    let opened <- FdStream.open_file path FdStream.read_mode;
    IO.read_bytes_opened opened
}

/// The last `n` bytes of the file at `path`, read from `size - n` so the
/// rest is never read: for following a log that may be large. A missing
/// file is `not_found`, and a pipe (which cannot seek) is an error. The
/// text never starts inside a UTF-8 character, and NUL bytes read as
/// spaces.
pub def IO.read_tail (path : Path) (n : I64) : IO (Result StreamError String) := do {
    let opened <- FdStream.open_file path FdStream.read_mode;
    IO.tail_opened opened n
}

def IO.tail_opened (opened : Result StreamError FdStream) (n : I64) : IO (Result StreamError String) :=
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => IO.tail_of (s) n
    }

def IO.tail_of (s : FdStream) (n : I64) : IO (Result StreamError String) := do {
    let size <- FdStream.seek (s) 0 FdStream.seek_end;
    IO.tail_sized s n size
}

def IO.tail_sized (s : FdStream) (n : I64) (size : Result StreamError I64) : IO (Result StreamError String) :=
    match size {
        Result.err e => IO.tail_failed s e,
        Result.ok z => IO.tail_from s (IO.tail_offset z n)
    }

/// The offset to start a tail at. A separate def because a `Result.ok`
/// binder is typed by the constructor's `A`, which the affine walk cannot
/// name as `I64`; mentioning `z` twice in `tail_sized` is then an affine
/// violation, while an `I64` parameter may be read twice.
def IO.tail_offset (z : I64) (n : I64) : I64 :=
    if z > n then z - n else 0

def IO.tail_failed (s : FdStream) (e : StreamError) : IO (Result StreamError String) := do {
    let _ <- Stream.close (s);
    return (Result.err e)
}

def IO.tail_from (s : FdStream) (from : I64) : IO (Result StreamError String) := do {
    let _ <- FdStream.seek (s) from FdStream.seek_start;
    let bytes <- IO.read_bytes_all s;
    return (IO.tail_result from bytes)
}

def IO.tail_result (from : I64) (r : Result StreamError (List U8)) : Result StreamError String :=
    match r {
        Result.err e => Result.err e,
        Result.ok bytes => Result.ok (IO.tail_text from bytes)
    }

/// A tail cut mid-file loses at most three continuation bytes (0b10xxxxxx)
/// at its front; NUL becomes a space, since a String ends at one.
pub def IO.tail_text (from : I64) (bytes : List U8) : String :=
    let whole : List U8 := if from > 0 then IO.drop_continuations 3 bytes else bytes in
    String.from_list (List.map (fn (b : U8) => if U8.beq b 0u8 then 32u8 else b) whole)

#[partial]
def IO.drop_continuations (budget : I64) (bytes : List U8) : List U8 :=
    match bytes {
        List.empty => List.empty,
        List.cons b rest =>
            if Bool.and (budget > 0) (Bool.and (U8.to_i64 b > 127) (U8.to_i64 b < 192))
            then IO.drop_continuations (budget - 1) rest
            // Rebuild rather than return the scrutinee: the match already
            // spends the parameter's affine budget, and a second mention
            // (returning `bytes`) is a `copy_required`.
            else List.cons b rest
    }

def IO.read_bytes_opened (opened : Result StreamError FdStream) : IO (Result StreamError (List U8)) :=
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => IO.read_bytes_all (s)
    }

def IO.read_bytes_all (s : FdStream) : IO (Result StreamError (List U8)) := do {
    let chunks <- IO.read_chunks s List.empty;
    let _ <- Stream.close (s);
    IO.read_bytes_joined chunks
}

def IO.read_bytes_joined (chunks : Result StreamError (List ByteBuf)) : IO (Result StreamError (List U8)) :=
    match chunks {
        Result.err e => IO.pure (Result.err e),
        Result.ok bufs => IO.read_bytes_flatten bufs
    }

def IO.read_bytes_flatten (bufs : List ByteBuf) : IO (Result StreamError (List U8)) :=
    match bufs {
        List.empty => IO.pure (Result.ok List.empty),
        List.cons one rest =>
            match rest {
                List.empty => IO.buf_bytes_result one,
                List.cons _ _ => IO.gather_bytes (List.cons one rest)
            }
    }

def IO.buf_bytes_result (b : ByteBuf) : IO (Result StreamError (List U8)) := do {
    let src := b;
    let n := ByteBuf.length (src);
    let bytes <- ByteBuf.to_list (src) n;
    let _ <- ByteBuf.free b;
    return (Result.ok bytes)
}

def IO.gather_bytes (bufs : List ByteBuf) : IO (Result StreamError (List U8)) :=
    // Two passes are needed (the size, then the copy), and a `List ByteBuf`
    // has no `Clone` -- a `ByteBuf` is mutable, so it deliberately has none.
    // The list is therefore named ONCE and the pass that consumes it receives
    // it as its own parameter; `IO.total_length` only READS each chunk.
    let all := bufs in
    IO.gather_bytes_sized (IO.total_length all) all

def IO.gather_bytes_sized (dst_size : I64) (bufs : List ByteBuf) : IO (Result StreamError (List U8)) := do {
    let dst <- ByteBuf.alloc dst_size;
    let dst2 <- IO.copy_chunks dst 0 bufs;
    IO.buf_bytes_result dst2
}

def IO.read_opened (opened : Result StreamError FdStream) : IO (Result StreamError String) :=
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => IO.read_all (s)
    }

def IO.read_all (s : FdStream) : IO (Result StreamError String) := do {
    let chunks <- IO.read_chunks s List.empty;
    let _ <- Stream.close (s);
    IO.read_joined chunks
}

def IO.read_joined (chunks : Result StreamError (List ByteBuf)) : IO (Result StreamError String) :=
    match chunks {
        Result.err e => IO.pure (Result.err e),
        Result.ok bufs => IO.read_text bufs
    }

def IO.read_text (bufs : List ByteBuf) : IO (Result StreamError String) := do {
    let text <- IO.chunks_text bufs;
    return (Result.ok text)
}

/// The chunks read so far are `acc_rev`, newest first. Every chunk is
/// freed on the error path; on success the caller owns them.
#[terminating]
def IO.read_chunks (s : FdStream) (acc_rev : List ByteBuf) : IO (Result StreamError (List ByteBuf)) := do {
    let r <- Stream.read (s) IO.read_chunk_size;
    IO.read_chunk_got s acc_rev r
}

#[terminating]
def IO.read_chunk_got (s : FdStream) (acc_rev : List ByteBuf) (r : Result StreamError ByteBuf) : IO (Result StreamError (List ByteBuf)) :=
    match r {
        Result.err e => IO.read_failed acc_rev e,
        Result.ok buf =>
            // A `ByteBuf` is LINEAR: exactly one consumer. The length probe runs
            // through a `let` alias of the same owner, and the two branches below
            // are the owner's only two possible fates -- one each, never both.
            let src := buf in
            IO.read_chunk_probe s acc_rev src
    }

/// Probe the length, then hand the owner to the branch helper. `src` is a
/// parameter, so the `let` alias in the caller is its LAST read of `buf`.
#[terminating]
def IO.read_chunk_probe (s : FdStream) (acc_rev : List ByteBuf) (src : ByteBuf)
    : IO (Result StreamError (List ByteBuf)) :=
    IO.read_chunk_branch s acc_rev (ByteBuf.length src == 0) src

/// The branch taken after the length probe. `buf` is a PARAMETER here, so the
/// two arms are its two possible fates and neither reads it twice.
#[terminating]
def IO.read_chunk_branch (s : FdStream) (acc_rev : List ByteBuf) (empty : Bool)
    (buf : ByteBuf) : IO (Result StreamError (List ByteBuf)) :=
    if empty
    then IO.read_at_eof acc_rev buf
    else IO.read_chunks s (List.cons buf acc_rev)

#[terminating]
def IO.read_at_eof (acc_rev : List ByteBuf) (eof : ByteBuf) : IO (Result StreamError (List ByteBuf)) := do {
    let _ <- ByteBuf.free eof;
    return (Result.ok (List.reverse acc_rev))
}

def IO.read_failed (acc_rev : List ByteBuf) (e : StreamError) : IO (Result StreamError (List ByteBuf)) := do {
    let _ <- IO.free_all acc_rev;
    return (Result.err e)
}

#[terminating]
def IO.free_all (bufs : List ByteBuf) : IO Unit :=
    match bufs {
        List.empty => IO.pure Unit.unit,
        List.cons b rest => IO.free_then b rest
    }

#[terminating]
def IO.free_then (b : ByteBuf) (rest : List ByteBuf) : IO Unit := do {
    let _ <- ByteBuf.free b;
    IO.free_all rest
}

/// Decode `bufs` as one text, freeing each. One chunk -- every file
/// under 64 KiB -- decodes directly; more are copied into a single
/// buffer first.
def IO.chunks_text (bufs : List ByteBuf) : IO String :=
    match bufs {
        List.empty => IO.pure "",
        List.cons one rest =>
            match rest {
                List.empty => IO.buf_text one,
                List.cons _ _ =>
                    // The length is measured BEFORE the walk, because
                    // `IO.copy_chunks` frees each chunk as it copies. A
                    // `List ByteBuf` has no `Clone`, so the size is passed in
                    // rather than recomputed from a duplicated list.
                    IO.gathered_text (List.cons one rest)
            }
    }

def IO.buf_text (b : ByteBuf) : IO String := do {
    let src := b;
    let n := ByteBuf.length (src);
    let text <- ByteBuf.to_string (src) n;
    let _ <- ByteBuf.free b;
    return text
}

/// Gather `bufs` into one buffer, then decode it.
///
/// Two passes are needed (the size, then the copy), and a `List ByteBuf` has no
/// `Clone`. The list is therefore named ONCE here and the pass that consumes it
/// receives it as its own parameter -- `IO.total_length` only READS each chunk's
/// length, so the binder survives the measurement.
def IO.gathered_text (bufs : List ByteBuf) : IO String :=
    let all := bufs in
    IO.gathered_sized (IO.total_length all) all

/// The copy pass: `dst_size` was measured from the very `bufs` below.
def IO.gathered_sized (dst_size : I64) (bufs : List ByteBuf) : IO String := do {
    let dst <- ByteBuf.alloc dst_size;
    let dst2 <- IO.copy_chunks dst 0 bufs;
    IO.buf_text dst2
}

#[terminating]
def IO.total_length (bufs : List ByteBuf) : I64 :=
    match bufs {
        List.empty => 0,
        List.cons b rest => ByteBuf.length b + IO.total_length rest
    }

/// Copy each of `bufs` into `dst` from `offset` on, freeing each. The
/// destination is consumed and returned (view-types P2's shape), so a
/// linear caller never mentions it twice.
#[terminating]
def IO.copy_chunks (dst : ByteBuf) (offset : I64) (bufs : List ByteBuf) : IO ByteBuf :=
    match bufs {
        List.empty => IO.pure dst,
        List.cons b rest => IO.copy_chunk dst offset b rest
    }

#[terminating]
def IO.copy_chunk (dst : ByteBuf) (offset : I64) (b : ByteBuf) (rest : List ByteBuf) : IO ByteBuf := do {
    let src := b;
    let n := ByteBuf.length (src);
    let dst2 <- ByteBuf.copy_into dst offset (src);
    let _ <- ByteBuf.free b;
    IO.copy_chunks dst2 (offset + n) rest
}

// ── Built on the OS floor (`sys`) ───────────────────────────────────────
// These four were natives with an implementation in C and another in the
// interpreter. Each is now ordinary Monad over `Sys.stat`/`Sys.lstat`, so
// there is ONE implementation and both backends run it: the "is this a
// directory" test is `st_mode & S_IFMT`, evaluated in Monad, instead of a
// second C copy of the same idea.
//
// The distinction `file_exists` keeps is the one its callers depend on:
// a MISSING path is `false`, while a path that exists but cannot be
// examined (EACCES on a parent directory) is also `false` -- both are "I
// could not prove it exists". Following symlinks (`stat`, not `lstat`) is
// deliberate and matches the C this replaces, which used `fopen`.

/// Does `path` exist, following symlinks?
pub def IO.file_exists_native (path : String) : IO Bool := do {
    let r <- Sys.stat path;
    return (stat_found r)
}

def stat_found (r : Result SysError Stat) : Bool :=
    match r {
        Result.ok _ => true,
        Result.err _ => false,
    }

/// Is `path` a directory, following symlinks?
pub def IO.is_dir_native (path : String) : IO Bool := do {
    let r <- Sys.stat path;
    return (stat_is_dir r)
}

def stat_is_dir (r : Result SysError Stat) : Bool :=
    match r {
        Result.ok s => Stat.is_dir s,
        Result.err _ => false,
    }

/// A file's size in bytes, or -1 when it cannot be `stat`ed -- the
/// convention `IO.file_size` above decodes into `Option.none`.
pub def IO.file_size_raw (path : String) : IO I64 := do {
    let r <- Sys.stat path;
    return (stat_size_or r)
}

def stat_size_or (r : Result SysError Stat) : I64 :=
    match r {
        Result.ok s => Stat.size s,
        Result.err _ => 0 - 1,
    }

// Bare entry names (not full paths), sorted, one directory level. `Sys`
// does the opening, the per-entry stepping and the sorting; an unreadable
// directory is an empty listing, which is the shape the old native
// answered (the runtime has no error channel for this call).
pub def IO.list_dir_native (path : String) : IO (List String) := do {
    let r <- Sys.list_dir path;
    return (names_or_empty r)
}

def names_or_empty (r : Result SysError (List String)) : List String :=
    match r {
        Result.ok names => names,
        Result.err _ => List.empty,
    }

// `pub`: three motes outside `std` read the environment through this --
// `lang/src/mote.mo`'s toolchain-root discovery, `llvm/src/link.mo`'s
// build-commit override, and `build/src/store.mo`'s MONAD_TARGET_DIR --
// and the cross-mote warning was already pointing at it before the third
// arrived.
// On `Sys.getenv`. `none` is BOTH "unset" and "could not be read", which
// is what this returned before too: the native answered `none` for an
// unset variable, and the two other `sys_str` failures (EINVAL for a name
// containing NUL, EACCES) cannot be told apart by a caller that only asks
// "is it there".
pub def IO.get_env (s : String) : IO (Option String) := do {
    let r <- Sys.getenv s;
    return (env_or_none r)
}

def env_or_none (r : Result SysError String) : Option String :=
    match r {
        Result.ok v => Option.some v,
        Result.err _ => Option.none,
    }

// ── Raw stdio ───────────────────────────────────────────────────────────
// The group below is the byte-level half of stdio, over `std/stream.mo`'s
// `FdStream.stdin`/`stdout`/`stderr`: `IO.println` writes
// a line to stdout and `IO.read_file` reads a whole named file, and
// neither is usable when the process's own stdin/stdout IS the channel.
// That is the language server's situation, and it is why each of these
// exists:
//
//   - an LSP peer speaks a framed protocol over stdout (`Content-Length:
//     N\r\n\r\n<JSON>`), so a frame must go out VERBATIM -- one extra
//     newline from `println` corrupts the stream and desynchronizes the
//     peer's parser permanently;
//   - diagnostics/progress logging has to go to stderr instead, and
//     must be flushed at once (a log line is worthless if it sits in a
//     buffer until the process exits, which for a server is never);
//   - a frame's header can be split across two reads by the OS, so the
//     reader must be able to ask for "up to N bytes, as many as are
//     ready, right now" and accumulate a byte stream itself.
//
// Being a byte stream is the whole reason these are separate from the
// line- and String-oriented natives: the caller slices the accumulated
// bytes at BYTE offsets taken from `Content-Length`, so every byte has
// to arrive unaltered.

// Write `text` to `s` verbatim, discarding a write error: the stdio
// writers' type has no error channel, and a vanished stdout/stderr
// reader kills the process by SIGPIPE before an error could surface
// (`stdio_die_on_epipe`, runtime.c; the interpreter mirrors it).
pub def IO.write_to (s : FdStream) (text : String) : IO Unit := do {
    let buf <- ByteBuf.of_string text;
    let bs := buf;
    let _ <- Stream.write s (bs);
    ByteBuf.free buf
}

// One line from stdin, WITHOUT its trailing newline. `Result.ok
// Option.none` at EOF, meaning nothing at all was read -- a final line
// with no trailing newline is still `Option.some line`, so a caller
// reading a sequence of lines terminates on `none` rather than on an
// empty string. `\r` is
// NOT stripped (the caller wants the bytes the peer actually sent). A
// read error is a `Result.err`, distinct from end of input.
//
// One byte per read (`FdStream.read_line_bounded`), so the bytes after
// the line stay in the kernel for the caller's next `read_stdin_exact`
// or `poll(2)` -- a reader that read ahead would desynchronize both.
pub def IO.read_line : IO (Result StreamError (Option String)) :=
    FdStream.read_line_bounded FdStream.stdin 0 PartialLinePolicy.deliver

#[native "read_stdin_exact"]
priv def read_stdin_exact (n : I64) : RawIO String

// Blocking read of UP TO `n` bytes from stdin, returning exactly the
// bytes read. A result SHORTER than `n` -- including "" -- means EOF;
// `n <= 0` returns "". Bytes, not characters: see this group's own
// comment, the caller accumulates the result and slices it at byte
// offsets, so a chunk may end in the middle of a multi-byte UTF-8
// character and must still be handed over unaltered.
pub def IO.read_stdin_exact (n : I64) : IO String := IO.mk (read_stdin_exact n)

// Write `s` to stdout VERBATIM -- no trailing newline, which is the
// whole difference from `IO.println`. No flush either: a protocol
// writer batches a frame's pieces and calls `IO.flush_stdout` once the
// frame is complete.
pub def IO.write_stdout (s : String) : IO Unit := IO.write_to FdStream.stdout s

#[native "flush_stdout"]
priv def flush_stdout : RawIO Unit

// Flush stdout. Needed because stdout is block-buffered when it is a
// pipe (which is how a language server's peer reads it), so a written
// frame stays invisible to the peer until this runs. The one stdio
// operation the stream primitives cannot express.
pub def IO.flush_stdout : IO Unit := IO.mk flush_stdout

// Write `s` to stderr verbatim, no trailing newline, flushed at once:
// a log line must not sit in a buffer, and it must never interleave
// into the protocol stream on fd 1.
pub def IO.write_stderr (s : String) : IO Unit := IO.write_to FdStream.stderr s

#[native current_time]
priv def current_time_raw : RawIO I64

// Milliseconds since the Unix epoch, from the system WALL clock
// (`SystemTime::now`, rust/core/src/core_native.rs). Use it for differences
// between two readings; because it is the wall clock and not a
// monotonic one, a clock adjustment (NTP, a manual set, a suspend) can
// make a later reading SMALLER than an earlier one, so a computed
// interval can come out negative -- callers that render a duration
// must handle that (`fmt_dur_ns`, lang/codegen/test_driver.mo, clamps
// it to zero).
//
// TODO: back this with a genuinely monotonic source
// (`Instant`/`CLOCK_MONOTONIC`), which is what an interval timer
// actually wants; the epoch-based reading would then move to a
// separate `IO.current_time_epoch` for the callers that want a real
// timestamp. Documented as the wall clock rather than quietly changed
// because the two natives must agree across BOTH runtimes at once.
//
// `IO` because reading a clock is a side effect in the same sense
// reading a file is: two calls in one expression may legitimately differ,
// so it must not be something the evaluator can duplicate, reorder or
// share. `std/bench.mo`'s `Bench.now` is the name callers use.
pub def IO.current_time : IO I64 := IO.mk current_time_raw

#[native current_time_nano]
priv def current_time_nano_raw : RawIO I64

// Nanoseconds since the Unix epoch, from the same system WALL clock as
// `IO.current_time` above -- same caveats (a backwards clock step can
// make an interval negative), just finer.
//
// Exists because per-test timing needs sub-millisecond resolution: the
// self-hosted test runner reports each test's duration the way the Rust
// runner's `format_duration` does (`rust/core/src/lib.rs`), and most tests
// finish well inside one millisecond, where `current_time` can only
// ever say "0ms". The native hands over RAW NANOSECONDS and nothing
// else -- every unit conversion and all the ns/us/ms/s formatting is
// done in Monad, by the driver this runner synthesizes
// (`lang/codegen/test_driver.mo`).
pub def IO.current_time_nano : IO I64 := IO.mk current_time_nano_raw

/// `clock_gettime(2)`: 0 is CLOCK_REALTIME, 1 is CLOCK_MONOTONIC, in
/// nanoseconds; `-errno` on failure (`-EINVAL` for another id), the sys
/// floor's convention. It moves to `sys/src/time.mo` with
/// `current_time_nano` once `std` builds on `sys`.
#[native "clock_now"]
priv def clock_now_raw (clock : I64) : RawIO I64

/// Nanoseconds since the Unix epoch from the wall clock, on every backend
/// (compiled `IO.current_time_nano` is monotonic). For timestamps, not
/// intervals: a clock step can move it backwards.
pub def IO.epoch_time_nano : IO I64 := IO.mk (clock_now_raw 0)

pub def IO.file_exists (path : Path) : IO Bool :=
    IO.file_exists_native (Path.to_string path)

pub def IO.is_dir (path : Path) : IO Bool :=
    IO.is_dir_native (Path.to_string path)

/// The size of the file at `path` in bytes (following symlinks), or
/// `none` when it does not exist or cannot be read.
pub def IO.file_size (path : Path) : IO (Option I64) := do {
    let n <- IO.file_size_raw (Path.to_string path);
    return (if n < 0 then Option.none else Option.some n)
}

/// The entries of the directory `path`, one level, sorted, each joined
/// onto `path` (`Path.file_name` gives the bare name back).
pub def IO.list_dir (path : Path) : IO (List Path) := do {
    let names <- IO.list_dir_native (Path.to_string path);
    return (List.map (fn (name : String) => Path.join path (Path.path name)) names)
}

// ── TCP networking ──────────────────────────────────────────────────────
// One connect primitive and four listener/accept natives, implemented
// ONLY by the self-hosted backend (`runtime/src/runtime.c`); the Rust
// evaluator deliberately has no TCP implementation, so a second one
// cannot drift away from this one.  These declarations are therefore
// the contract, and
// `slow_tests/src/codegen_wired_natives_e2e_tests.mo` is what holds the
// implementation to it:
//
//   tcp_connect_timeout
//                    the ONE connect implementation; `timeout_ms <= 0`
//                    blocks, a positive one is an absolute deadline.
//                    The host is resolved with `getaddrinfo` (so a name
//                    works, not just a literal address) and each
//                    address it returns is tried in turn; a name that
//                    does not resolve is `host_unresolved`
//   tcp_listen       binds `0.0.0.0:port`; port `0u16` asks the OS for
//                    one, read it back with `tcp_local_port`
//   tcp_accept       blocking; the stream is a NEW connection
//   tcp_local_port   the port the listener actually bound; a failure
//                    returns 0 (the type has no `Result` channel)
//
// `IO.tcp_connect` is the blocking spelling of the same primitive, not a
// second native.
//
// Connections AND listeners are `FdStream`s (std/stream.mo): read, write
// and close them with `Stream.read`/`write`/`close` -- end of stream is
// a zero-length buffer, a write writes everything -- and take the raw
// descriptor for an FFI call (`SSL_set_fd` in motes/tls) with
// `FdStream.raw_fd`. Reading or writing a listener is a runtime
// `invalid_input`, not a type error.

#[native "tcp_connect_timeout"]
priv def tcp_connect_timeout (host : String) (port : U16) (timeout_ms : I64) : RawIO (Result (Pair I64 String) FdStream)

#[native "tcp_listen"]
priv def tcp_listen (port : U16) : RawIO (Result (Pair I64 String) FdStream)

#[native "tcp_listen_on"]
priv def tcp_listen_on (host : String) (port : U16) : RawIO (Result (Pair I64 String) FdStream)

#[native "tcp_accept"]
priv def tcp_accept (listener : FdStream) : RawIO (Result (Pair I64 String) FdStream)

#[native "tcp_local_port"]
priv def tcp_local_port (listener : FdStream) : RawIO U16

/// Connect with a deadline, including the per-address connect attempts.
/// Name resolution (`getaddrinfo`) still has no timeout.
pub def IO.tcp_connect_timeout (host : String) (port : U16) (timeout_ms : I64) : IO (Result StreamError FdStream) := do {
    let r <- IO.mk (tcp_connect_timeout host port timeout_ms);
    return (stream_result r)
}

/// Blocking connect: the zero-deadline spelling of `IO.tcp_connect_timeout`.
pub def IO.tcp_connect (host : String) (port : U16) : IO (Result StreamError FdStream) :=
    IO.tcp_connect_timeout host port 0i64

pub def IO.tcp_listen (port : U16) : IO (Result StreamError FdStream) := do {
    let r <- IO.mk (tcp_listen port);
    return (stream_result r)
}

/// Listen on a specific host address or name (`"127.0.0.1"`, `"localhost"`,
/// `""` for the wildcard) instead of always `0.0.0.0`.
pub def IO.tcp_listen_on (host : String) (port : U16) : IO (Result StreamError FdStream) := do {
    let r <- IO.mk (tcp_listen_on host port);
    return (stream_result r)
}

pub def IO.tcp_accept (listener : FdStream) : IO (Result StreamError FdStream) := do {
    let r <- IO.mk (tcp_accept listener);
    return (stream_result r)
}

pub def IO.tcp_local_port (listener : FdStream) : IO U16 := IO.mk (tcp_local_port listener)

// TODO support constraints
// def IO.fprintln [ToString A] (a: A) : IO Unit :=
//   IO.println (ToString.to_string a)
