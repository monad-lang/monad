/// A cursor over /proc text: one pass, no intermediate lists.
///
/// WHY NOT `String.split`. A process-table sample reads ~500 `stat` files per
/// tick, and `String.split` answers a `List String` per line -- 52 cons cells
/// plus 52 `String.slice` allocations for one `stat` line, thrown away as soon
/// as the parser has read the field it wanted. `Split.field` instead returns
/// the field's text AND the cursor just past its separator, so a parser reads
/// the eleven fields it needs and stops, having allocated only those slices.
///
/// The cursor is a plain byte offset into the whole text. /proc is ASCII and
/// `String.slice`/`String.length` are byte-oriented, so an offset never lands
/// mid-character here; stepping by a byte rather than by a codepoint is
/// deliberate, because a UTF-8-aware walk pays `String.drop`'s per-character
/// cost on every byte of a 52-field line.
///
/// The namespace is `Split`, not `Text`: `sys::text` already owns `Text.*`,
/// and a caller that wants the floor's `Text.sort` as well as this cursor
/// would otherwise be naming two different declarations `Text.field` and
/// `Text.words` in one scope. Monad has no import renaming, so the namespace
/// is the only place that distinction can live.
///
/// PURE: no IO, no natives. That is what makes the parsers testable against
/// captured fixtures instead of against whatever machine CI runs on.
///
/// ── WHAT THIS CANNOT READ: NUL-separated files ─────────────────────────
///
/// `String` stops at the first NUL byte on this floor. MEASURED on the
/// tree-built compiler: `String.from_list [65u8, 0u8, 66u8]` has length 1,
/// and `Sys.read_small "/proc/self/environ"` (a real environ is hundreds of
/// bytes) answers 36 bytes with ZERO NUL bytes in it -- the read stops at the
/// first terminator. `sys/src/sys.mo` records the same constraint as the
/// reason `list_dir` is newline-joined rather than NUL-joined, and it is why
/// there is no `split_nul` here: a splitter for a byte the floor cannot
/// deliver would be a function whose only caller is a test.
///
/// `cmdline` and `environ` are therefore NOT parsable until a `ByteBuf`
/// reader exists (plans/library-ideas/system.md's `bytebuf_get_u8` item, which
/// needs `ByteBuf` reachable from `sys`). `Comm.fallback` in `proc.mo` is the
/// migration path, not a missing feature.

/// One field: its text, and the offset just past the separator ending it.
///
/// A struct rather than a `Pair`, because a caller reads both halves and the
/// field names say which is which. `Copy`, because a cursor record is an
/// immutable value.
pub struct Field {
    text : String,
    next : I64
}

/// `Copy` on purpose, and it is load-bearing rather than decorative: a parser
/// reads `f.text` and `f.next` off one binding, which is two reads of an
/// affine value. The affine walk gives a match-pattern binder an unresolved
/// type variable, so `Copy` must be reachable from the DECLARED type -- which
/// is why callers bind with `let f : Field := ...` rather than through a
/// `match`. `llvm/src/ir.mo`'s `LLVMValue` instance is the same shape for the
/// same reason.
pub instance Copy Field {
    def copy (f : Field) : Pair Field Field := Pair.pair f f
}

/// The byte at `i`, or -1 past the end. The sentinel keeps every scan loop
/// total without an `Option` match per byte.
///
/// `#[terminating]`: nothing here recurses, but the checker wants the proof
/// the moment a caller's index arithmetic is opaque to it.
pub def Split.byte_at (s : String) (i : I64) : I64 :=
    match String.get s i {
        Option.some b => U8.to_i64 b,
        Option.none => 0 - 1,
    }

/// Is `n` a separator /proc puts between fields?
///
/// Space is the ordinary one; `\t` appears in `status` (`Name:\thead`) and a
/// `\n` ends a line. Treating all three alike is what lets one cursor read a
/// `stat` line AND a whole `status` file. `n < 0` (past the end) is not a
/// separator, which is what stops `skip_seps` at the end of input.
pub def Split.is_sep (n : I64) : Bool :=
    Bool.or (I64.beq n 32) (Bool.or (I64.beq n 9) (I64.beq n 10))

/// Skip separators forward from `i`, answering the first non-separator.
///
/// `#[terminating]`: `i` strictly increases and the text's length is fixed, so
/// the walk halts at the end -- the checker cannot see that through the `-1`
/// sentinel, so it is told.
#[terminating]
pub def Split.skip_seps (s : String) (i : I64) : I64 :=
    if Split.is_sep (Split.byte_at s i)
    then Split.skip_seps s (i + 1)
    else i

/// The index of the separator ending the field that starts at `start`, or
/// `stop` when the field runs to the end.
#[terminating]
pub def Split.field_end (s : String) (start : I64) (stop : I64) : I64 :=
    if I64.lt start stop
    then
        if Split.is_sep (Split.byte_at s start)
        then start
        else Split.field_end s (start + 1) stop
    else stop

/// The next field at or after `i`, with the cursor just past it.
///
/// Past the end of input it answers `{ text := "", next := n }`, where `n` is
/// the length. An empty `text` is the end-of-input signal, which is
/// unambiguous because `skip_seps` has already dropped repeated separators, so
/// a real field is never empty.
pub def Split.field (s : String) (i : I64) : Field :=
    let start : I64 := Split.skip_seps s i in
    let stop : I64 := Split.field_end s start (String.length s) in
    // Bound with an annotation: a bare struct literal in return position is
    // the documented miscompile (AGENTS.md "Gotchas").
    let f : Field := { text := String.slice s start (stop - start), next := stop } in
    f

/// Count the fields from `i`. A caller that reads a line positionally uses
/// this to reject a short one before indexing into it.
#[terminating]
pub def Split.count_fields (s : String) (i : I64) : I64 :=
    let at : I64 := Split.skip_seps s i in
    let n : I64 := String.length s in
    if I64.lt at n
    then I64.add 1 (Split.count_fields s (Split.field_end s at n))
    else 0

/// Everything from `i` to the end of the text.
///
/// Bound with an annotation at the call site, not here: the two reads are of
/// an affine `String`, and `String` is `Copy`, so `n` may be read twice.
pub def Split.rest (s : String) (i : I64) : String :=
    let n : I64 := String.length s in
    if Bool.not (I64.lt i n)
    then ""
    else String.slice s i (n - i)

/// The index of the newline ending the line that starts at or after `i`, or
/// the text's length when the line is unterminated.
///
/// This is what keeps `key_value` from swallowing the REST of a status file:
/// the value runs to the end of its LINE, not to the end of the text.
#[terminating]
pub def Split.line_end (s : String) (i : I64) : I64 :=
    let n : I64 := String.length s in
    if I64.lt i n
    then
        if I64.beq (Split.byte_at s i) 10
        then i
        else Split.line_end s (i + 1)
    else n

/// The index of the first `want` byte in `[i, stop)`, or -1.
#[terminating]
pub def Split.find_byte (s : String) (i : I64) (stop : I64) (want : I64) : I64 :=
    if I64.lt i stop
    then
        if I64.beq (Split.byte_at s i) want
        then i
        else Split.find_byte s (i + 1) stop want
    else 0 - 1

/// A `Key:` TAB `value` line as `(Key, value)`, or `none` for a line without a
/// colon.
///
/// A status file is fifty-odd of these, and it must be read by LINE, not by
/// field: the tab after the colon makes the key and the value two separate
/// FIELDS, so a field-based reader answers an empty value every time. The
/// value is therefore "everything from just past the first colon to the end of
/// this line", left-trimmed.
///
/// Only the first colon on the line splits, so a value that itself contains a
/// colon (a Security line, say) survives intact.
pub def Split.key_value (s : String) (i : I64) : Option (Pair String String) :=
    let from : I64 := i in
    let stop : I64 := Split.line_end s from in
    let colon : I64 := Split.find_byte s from stop 58 in
    if I64.lt colon 0
    then Option.none
    else
        let value_start : I64 := colon + 1 in
        let pair : Pair String String := Pair.pair
            (String.slice s from (colon - from))
            (Split.trim_left (String.slice s value_start (stop - value_start))) in
        Option.some pair

/// Drop leading spaces and tabs.
///
/// `status` separates `Key:` from its value with a TAB, and `String.trim`
/// would also strip the value's trailing whitespace -- which is meaningful for
/// a `Groups:` list.
#[terminating]
pub def Split.trim_left (s : String) : String :=
    if String.is_empty s
    then s
    else
        if Split.is_sep (Split.byte_at s 0)
        then Split.trim_left (String.drop 1 s)
        else s

/// Drop trailing spaces and tabs.
///
/// The complement of `trim_left`, and needed by the ONE caller that reads text
/// from before a delimiter rather than after it: `stat`'s pid is
/// `<pid> (comm) ...`, so the text before the `(` carries the separating
/// space and `Pid.of_string` (which requires every byte to be a digit) would
/// otherwise reject a perfectly good pid.
///
/// Walks from the end for the first byte that is not a separator, then slices
/// once: `String.slice`/`drop` are byte-oriented, so this is O(length) with a
/// single allocation rather than one per stripped byte.
#[terminating]
pub def Split.trim_right (s : String) : String :=
    let n : I64 := String.length s in
    if I64.lt n 1
    then s
    else Split.trim_right_at s (n - 1)

/// The end index of `s` with its trailing separators removed.
///
/// `n - 1` is the LAST byte; an all-separator text walks to -1, and
/// `String.slice s 0 0` is the empty string, which is the right answer.
#[terminating]
def Split.trim_right_at (s : String) (end : I64) : String :=
    if I64.lt end 0
    then ""
    else
        if Split.is_sep (Split.byte_at s end)
        then Split.trim_right_at s (end - 1)
        else String.slice s 0 (end + 1)
