/// Errors: every failure the engine can report, positioned.
///
/// One error type with a `kind` field rather than five sibling types, because
/// a host does not care which stage failed -- it cares what to TELL the user
/// and what to exit with. The kind is also the binary's exit code
/// (`CbError.exit_code`), which is the `motes/ply` convention: a caller that
/// only wants "did it work" reads the code, and a caller that wants the
/// diagnostic reads the span.
///
/// A span is a byte range into the ORIGINAL source, never into a token or an
/// AST: the whole point of positioning a lexer error is that the reader can
/// put a caret under the byte that was wrong.
use std::list {}

/// Half-open byte range `[start, end)` into the source the caller handed us.
pub struct CbSpan {
    start : I64,
    end : I64,
}

/// Two integers: every reader of a span wants both ends, so it has to be
/// shareable (`CbError.render` reads `start` and `end`, and the affine rule
/// would otherwise refuse).
pub instance Copy CbSpan {
    def copy (s : CbSpan) : Pair CbSpan CbSpan := Pair.pair s s
}

pub def CbSpan.span (start : I64) (end : I64) : CbSpan :=
    let s : CbSpan := { start := start, end := end } in s

pub def CbSpan.start (s : CbSpan) : I64 := s.start

pub def CbSpan.end (s : CbSpan) : I64 := s.end

pub def CbSpan.length (s : CbSpan) : I64 :=
    if I64.lt s.start s.end then s.end - s.start else 0i64

/// The empty span at `at`. A lexer that consumed nothing still has to point
/// somewhere, and "where the cursor was" is the honest answer.
pub def CbSpan.zero (at : I64) : CbSpan := CbSpan.span at at

/// Which stage rejected the input. The order here matters: it is the exit
/// code, and the numbers are the ones `plans/library-ideas/javascript-engine.md`
/// §Phase 6 fixes (`2` lex, `3` parse, `4` link, `5` throw, `6` fuel, `7`
/// unsupported feature), with `0`/`1` reserved for success and usage.
pub type CbErrorKind {
    cb_err_lex,
    cb_err_parse,
    cb_err_link,
    cb_err_throw,
    cb_err_out_of_fuel,
    cb_err_unsupported,
}

/// A positioned failure: what kind, exactly where, and what to say.
pub struct CbError {
    kind : CbErrorKind,
    span : CbSpan,
    message : String,
}

/// An error is immutable and read more than once wherever it is reported (a span
/// for the caret, a kind for the exit code, a message for the reader), so duplicating
/// it is a pointer duplicate rather than a copy of the message.
pub instance Copy CbError {
    def copy (e : CbError) : Pair CbError CbError := Pair.pair e e
}

pub instance Copy CbErrorKind {
    def copy (k : CbErrorKind) : Pair CbErrorKind CbErrorKind := Pair.pair k k
}

pub def cb_error (kind : CbErrorKind) (span : CbSpan) (message : String) : CbError :=
    let e : CbError := { kind := kind, span := span, message := message } in e

pub def CbError.kind (e : CbError) : CbErrorKind := e.kind

pub def CbError.span (e : CbError) : CbSpan := e.span

pub def CbError.message (e : CbError) : String := e.message

/// The binary's exit code for this failure class.
pub def CbError.exit_code (e : CbError) : I64 :=
    match e {
        { kind, span, message } => CbErrorKind.exit_code kind,
    }

pub def CbErrorKind.exit_code (k : CbErrorKind) : I64 :=
    match k {
        CbErrorKind.cb_err_lex => 2i64,
        CbErrorKind.cb_err_parse => 3i64,
        CbErrorKind.cb_err_link => 4i64,
        CbErrorKind.cb_err_throw => 5i64,
        CbErrorKind.cb_err_out_of_fuel => 6i64,
        CbErrorKind.cb_err_unsupported => 7i64,
    }

/// The kind's name, as a diagnostic prints it.
pub def CbErrorKind.name (k : CbErrorKind) : String :=
    match k {
        CbErrorKind.cb_err_lex => "lex",
        CbErrorKind.cb_err_parse => "parse",
        CbErrorKind.cb_err_link => "link",
        CbErrorKind.cb_err_throw => "throw",
        CbErrorKind.cb_err_out_of_fuel => "out of fuel",
        CbErrorKind.cb_err_unsupported => "unsupported",
    }

/// One line: `lex error at bytes 4..5: unterminated string`.
///
/// A byte range rather than a line:column, because turning an offset into a
/// line needs the whole source and this type deliberately does not carry it.
/// `CbError.render_at` is the form for a caller that has the source.
pub def CbError.render (e : CbError) : String :=
    match e {
        { kind, span, message } =>
            String.concat (String.concat (CbErrorKind.name kind) " error at bytes ")
                (String.concat (I64.to_string span.start)
                    (String.concat ".."
                        (String.concat (I64.to_string span.end)
                            (String.concat ": " message)))),
    }

pub def CbError.render_message (e : CbError) : String :=
    match e {
        { kind, span, message } =>
            String.concat (String.concat (CbErrorKind.name kind) " error: ") message,
    }

// ─── line:column from an offset ───

/// The 1-based line number containing byte `offset`, plus the 1-based column
/// within it.
///
/// A byte scan of at most `offset` bytes, and only on the diagnostic path, so
/// the lexer never pays for it. `\n` alone ends a line: ECMAScript's
/// LineTerminator set also has `\r`, `\u{2028}` and `\u{2029}`, and a `\r\n`
/// pair must count once, so `\r` is skipped rather than counted when a `\n`
/// follows it.
pub def CbError.line_col (source : String) (offset : I64) : Pair I64 I64 :=
    let bytes : List U8 := String.to_list source in
    cb_line_col_go bytes offset 0i64 1i64 1i64

#[terminating]
def cb_line_col_go (bytes : List U8) (offset : I64) (i : I64) (line : I64) (col : I64)
    : Pair I64 I64 :=
    if Bool.not (I64.lt i offset) then Pair.pair line col
    else
        match bytes {
            List.empty => Pair.pair line col,
            List.cons b rest =>
                if U8.beq b 10u8 then cb_line_col_go rest offset (i + 1i64) (line + 1i64) 1i64
                else cb_line_col_go rest offset (i + 1i64) line (col + 1i64),
        }
