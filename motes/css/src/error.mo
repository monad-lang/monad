/// CSS errors, and the `line:col` a caller shows for one.
///
/// `plans/library-ideas/css.md` §Errors. Two constructors, and the distinction is
/// load-bearing rather than cosmetic: `err_unsupported` names CSS that is VALID and
/// that this mote deliberately declines to implement (`@import`, `@font-face`,
/// `@media` bodies beyond the modelled subset), while `err_syntax` names text that is
/// not CSS at all. A caller that wants to tolerate the first can filter on the
/// constructor; it could not if both were one `String`. Nothing is silently dropped,
/// which is the `motes/toml` policy.
///
/// The offset is a BYTE offset, not a line/column. Lines are derived once, on
/// demand, from the source the caller still holds -- so the parser never threads a
/// line counter, and an error stays the same two words whether it came from a
/// one-line declaration or a megabyte sheet.
use std::list {}
use std::derive {derive_copy}
use std::derive {derive_beq}

/// What went wrong, and where.
///
/// `Copy`: an error is a value a caller compares, stores and re-renders, which is
/// ordinary code rather than a semantic duplicate (§"Copy instances" in the plan's
/// value-model note). `String` is already `Copy` (an immutable pointer), so the
/// instance is free.
#[derive BEq]
pub type CssError {
    /// Text that is not CSS: an unterminated string, a `{` with no rule, a
    /// declaration with no colon.
    err_syntax (message : String) (offset : I64),
    /// Valid CSS this mote declines to implement. A caller may choose to tolerate
    /// it; nothing else will be silently dropped in its place.
    err_unsupported (message : String) (offset : I64),
}

pub instance Copy CssError {
    def copy (e : CssError) : Pair CssError CssError := Pair.pair e e
}

/// Where the error is, as a byte offset.
pub def CssError.offset (e : CssError) : I64 :=
    match e {
        CssError.err_syntax _ at => at,
        CssError.err_unsupported _ at => at,
    }

/// Whether this error names CSS this mote declines to implement, as opposed to
/// text that is not CSS. The one predicate a tolerating caller needs.
pub def CssError.is_unsupported (e : CssError) : Bool :=
    match e {
        CssError.err_syntax _ _ => Bool.false,
        CssError.err_unsupported _ _ => Bool.true,
    }

/// The message, with no position.
pub def CssError.message (e : CssError) : String :=
    match e {
        CssError.err_syntax message _ => message,
        CssError.err_unsupported message _ => message,
    }

/// The `line:col` of a byte offset in `source`, both 1-based.
///
/// Walks the prefix once: `line` is the newline count + 1, and `col` is the offset's
/// distance from the start of its own line. Byte-based, like every offset in this
/// mote; a multi-byte character counts as its bytes, which is what a byte-oriented
/// parser can promise without decoding.
pub def CssError.position (e : CssError) (source : String) : String :=
    let at : I64 := CssError.offset e in
    let capped : I64 := if I64.lt (String.length source) at then String.length source else at in
    let prefix : String := String.slice source 0i64 capped in
    let line : I64 := I64.add (count_byte 10i64 prefix) 1i64 in
    let col : I64 := I64.add (I64.sub capped (line_start prefix capped)) 1i64 in
    String.concat_list [I64.to_string line, ":", I64.to_string col]

/// How many times byte `b` occurs in `s`.
///
/// `String.get s i` pays a full `strlen` for `i != 0` in a COMPILED binary
/// (`runtime/src/natives.mo`, `emit_string_get`), so this drops the front rather
/// than indexing: the cursor is always at offset 0, which is the one cheap read.
/// Self-tail-recursive so a compiled scan stays constant-stack for any input.
#[terminating]
def count_byte (b : I64) (s : String) : I64 :=
    if String.is_empty s then 0i64
    else
        match String.get s 0i64 {
            Option.some here =>
                if I64.beq (U8.to_i64 here) b
                then I64.add (count_byte b (String.drop 1i64 s)) 1i64
                else count_byte b (String.drop 1i64 s),
            Option.none => 0i64,
        }

/// The byte offset where the last line of `s` starts: 0 when there is no newline.
///
/// Same shape as `count_byte` -- drop the front, never index -- so one pass over the
/// prefix is one walk.
#[terminating]
def line_start (s : String) (at : I64) : I64 :=
    line_start_go s 0i64 0i64 at

/// `s` scanned from its front, remembering the offset just past the last newline.
#[terminating]
def line_start_go (s : String) (seen : I64) (last : I64) (at : I64) : I64 :=
    if String.is_empty s then last
    else if I64.beq seen at then last
    else
        match String.get s 0i64 {
            Option.some here =>
                if I64.beq (U8.to_i64 here) 10i64
                then line_start_go (String.drop 1i64 s) (I64.add seen 1i64) (I64.add seen 1i64) at
                else line_start_go (String.drop 1i64 s) (I64.add seen 1i64) last at,
            Option.none => last,
        }

/// `message` at `line:col`, the form a diagnostic prints.
pub def CssError.render (e : CssError) (source : String) : String :=
    String.concat_list
        [CssError.position e source, ": ", CssError.message e]
