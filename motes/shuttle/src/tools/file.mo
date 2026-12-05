/// `read`/`write`/`edit` -- agent-skills.md Phase 2's file tools.
///
/// `edit` has two forms:
///
///  * **snippet** (`old_string`/`new_string`) -- the one an agent should
///    use. The caller names the exact text to replace and what replaces it,
///    so changing three lines costs three lines, not the whole file.
///    Matching the snippet IS the staleness check: if the file changed under
///    the caller, the snippet no longer matches (or matches a different
///    count) and the edit is refused with a reason it can act on.
///  * **whole-file** (`expected_content`/`new_content`) -- the older form,
///    kept for callers that rewrite a file outright. It compares the whole
///    current content against `expected_content` before writing, so a write
///    based on a stale read is rejected rather than silently clobbering a
///    concurrent change.
///
/// The whole-file form was the ONLY form, and it was the dominant source of
/// tool errors in the field: ~51 `stale read` failures across six logged
/// runs, because any concurrent touch (a formatter run, a second edit)
/// invalidated a whole-file `expected_content`, and every retry resent the
/// entire old and new text.
use init::transformers {ResultT}
use shuttle::message_types {Content}
use shuttle::tools::file_args {ReadArgs, WriteArgs}
use json::json {Json, Json.get_object, Json.object_get, Json.get_str, Json.get_bool, Json.get_num, Json.get_num_i64}
use std::io {IO.read_file, IO.write_file, IO.is_dir}
use std::process {exec_cmd}
use std::stream {FdStream, Stream, StreamError}
use std::bytebuf {
    ByteBuf, ByteBuf.free_own, ByteBuf.length_own, ByteBuf.to_string_own,
}
use std::path {Path, Path.of, Path.parent, Path.to_string}
use http::strings {Strings.split_on}

def tool_err (id : String) (msg : String) : Content := Content.tool_result id msg true
def tool_ok (id : String) (msg : String) : Content := Content.tool_result id msg false

def number_line (n : I64) (line : String) : String :=
    String.concat (I64.to_string n) (String.concat ": " line)

#[partial]
def number_lines_from (n : I64) (lines : List String) : List String :=
    match lines {
        List.empty => List.empty,
        List.cons l rest => List.cons (number_line n l) (number_lines_from (n + 1) rest),
    }

/// Numbered lines, one allocation: the old `List.intercalate` is right-nested
/// under `String.concat` (neither tail nor linear), so numbering a 256 KB file
/// with short lines copied gigabytes per read.
def numbered_text_from (start : I64) (lines : List String) : String :=
    let joined : String := String.concat_list (number_lines_go start lines List.empty) in
    let n : I64 := String.length joined in
    // `number_lines_go` terminates every line, so drop the final newline the
    // old `intercalate` never added.
    if n < 1 then joined else String.slice joined 0 (n - 1)

// ── the line window ─────────────────────────────────────────────────────

/// `offset` (0-based first line) and `limit` (lines). Paging keeps a big
/// read out of the model's history, which re-sends every byte.
pub struct ReadWindow {
    offset : I64,
    limit : I64,
}

def read_window_default_limit : I64 := 2000

def int_of_key (key : String) (j : Json) : Option I64 :=
    match Json.get_object j {
        Result.err _ => Option.none,
        Result.ok o => match Json.object_get key o {
            Option.none => Option.none,
            Option.some v => match Json.get_num_i64 (Json.get_num v) {
                Result.ok n => Option.some n,
                Result.err _ => Option.none,
            },
        },
    }

def str_of_key (key : String) (j : Json) : Option String :=
    match Json.get_object j {
        Result.err _ => Option.none,
        Result.ok o => match Json.object_get key o {
            Option.none => Option.none,
            Option.some v => match Json.get_str v {
                Result.ok s => Option.some s,
                Result.err _ => Option.none,
            },
        },
    }

def bool_of_key (key : String) (j : Json) : Bool :=
    match Json.get_object j {
        Result.err _ => false,
        Result.ok o => match Json.object_get key o {
            Option.none => false,
            Option.some v => match Json.get_bool v {
                Result.ok b => b,
                Result.err _ => false,
            },
        },
    }

/// `offset` is the model's 1-based first line; absent means 1.
def read_window_of_json (j : Json) : ReadWindow :=
    let offset : I64 := match int_of_key "offset" j {
        Option.none => 0,
        Option.some n => if I64.lt n 1 then 0 else n - 1,
    } in
    let limit : I64 := match int_of_key "limit" j {
        Option.none => read_window_default_limit,
        Option.some n => if I64.lt n 1 then read_window_default_limit else n,
    } in
    let w : ReadWindow := { offset := offset, limit := limit } in
    w

#[partial]
def drop_lines (n : I64) (ls : List String) : List String :=
    if Bool.not (I64.lt 0 n) then ls
    else match ls {
        List.empty => List.empty,
        List.cons _ rest => drop_lines (n - 1) rest,
    }

#[partial]
def take_lines (n : I64) (ls : List String) : List String :=
    if Bool.not (I64.lt 0 n) then List.empty
    else match ls {
        List.empty => List.empty,
        List.cons x rest => List.cons x (take_lines (n - 1) rest),
    }

/// Whole lines up to `cap` bytes (the returned window's own budget).
#[partial]
def take_bytes_go (cap : I64) (used : I64) (ls : List String) (acc : List String) : List String :=
    match ls {
        List.empty => List.reverse acc,
        List.cons l rest =>
            let n : I64 := String.length l + 1 in
            if I64.gt (used + n) cap then List.reverse acc
            else take_bytes_go cap (used + n) rest (List.cons l acc),
    }

def take_bytes (cap : I64) (ls : List String) : List String :=
    take_bytes_go cap 0 ls List.empty

def window_range (w : ReadWindow) (shown : I64) : String :=
    if I64.lt shown 1
    then "[no lines in this range]"
    else String.concat_list ["[lines ", I64.to_string (w.offset + 1), "-", I64.to_string (w.offset + shown), " shown"]

/// The note under a windowed read. `scan` is how many bytes were read to
/// reach the offset (larger than the returned `max` when paging), and
/// `unreached` says the offset lies past that scan.
def window_marker (w : ReadWindow) (max : I64) (scan : I64) (byte_more : Bool) (unreached : Bool) (cut_bytes : Bool) (shown : I64) : String :=
    if unreached
    then String.concat "\n[offset is beyond the first " (String.concat (I64.to_string scan) " bytes; use search, or read from the start]")
    else if cut_bytes
    then String.concat "\n" (String.concat (window_range w shown) (String.concat "; truncated at " (String.concat (I64.to_string max) " bytes -- raise limit or page]")))
    else if byte_more
    then
        let cut : String :=
            if I64.lt 0 w.offset
            then String.concat "; the file continues past " (String.concat (I64.to_string scan) " bytes")
            else String.concat "; truncated at " (String.concat (I64.to_string max) " bytes -- page with offset/limit") in
        String.concat "\n" (String.concat (window_range w shown) (String.concat cut "]"))
    else if I64.lt 0 w.offset
    then String.concat "\n" (String.concat (window_range w shown) "]")
    else ""

#[terminating]
def number_lines_go (n : I64) (lines : List String) (acc : List String) : List String :=
    match lines {
        List.empty => List.reverse acc,
        List.cons l rest => number_lines_go (n + 1) rest (List.cons ((number_line n l) ++ "\n") acc),
    }

/// One chunk of the streaming read.
def read_chunk_bytes : I64 := 65536

/// Drop a trailing UTF-8 character that the byte cap cut in half. The joined
/// text ends on a byte boundary, not a character one; `String.get` gives the
/// raw bytes, and a lead byte with fewer continuation bytes left than its
/// sequence needs is a cut.
#[partial]
def byte_at (s : String) (i : I64) : U8 :=
    match String.get s i { Option.some b => b, Option.none => 0u8 }

def utf8_cont (b : U8) : Bool := U32.beq (U32.and (U8.to_u32 b) 0xC0u32) 0x80u32

def utf8_need (b : U8) : I64 :=
    if U8.lt b 0x80u8 then 1
    else if U32.beq (U32.and (U8.to_u32 b) 0xE0u32) 0xC0u32 then 2
    else if U32.beq (U32.and (U8.to_u32 b) 0xF0u32) 0xE0u32 then 3
    else 4

#[partial]
def last_lead_go (s : String) (i : I64) (steps : I64) : I64 :=
    if steps < 1 then i
    else if utf8_cont (byte_at s i) then last_lead_go s (i - 1) (steps - 1)
    else i

#[partial]
def trim_partial_utf8 (s : String) : String :=
    let n : I64 := String.length s in
    if n < 1 then s
    else
        let i : I64 := last_lead_go s (n - 1) 3 in
        if n - i < utf8_need (byte_at s i) then String.slice s 0 i else s

/// The first `max` bytes of the file and whether more remained -- read in
/// chunks and stopped at the budget. Reading the whole file and capping
/// afterwards (`IO.read_file` then `String.slice`) made `read /dev/zero` or a
/// multi-GB log an OOM before the cap ever ran.
pub def read_up_to (path : Path) (max : I64) : IO (Result StreamError (Pair String Bool)) := do {
    let opened <- FdStream.open_file path FdStream.read_mode;
    match opened {
        Result.err e => IO.pure (Result.err e),
        Result.ok s => read_chunks s max List.empty 0,
    }
}

def read_close_err (s : FdStream) (e : StreamError) : IO (Result StreamError (Pair String Bool)) := do {
    let _ <- Stream.close s;
    IO.pure (Result.err e)
}

def read_finish (s : FdStream) (acc : List String) (more : Bool) : IO (Result StreamError (Pair String Bool)) := do {
    let _ <- Stream.close s;
    // `;` here, not `in`: inside a do-block `let ... in` aborts the parse.
    let joined : String := String.concat_list (List.reverse acc);
    let text : String := if more then trim_partial_utf8 joined else joined;
    IO.pure (Result.ok (Pair.pair text more))
}

#[terminating]
def read_chunk_got (s : FdStream) (max : I64) (acc : List String) (total : I64) (buf : ByteBuf) : IO (Result StreamError (Pair String Bool)) :=
    match ByteBuf.length_own buf {
        Pair.pair un b => read_chunk_len s max acc total b (U64.to_i64 un),
    }

#[terminating]
def read_chunk_len (s : FdStream) (max : I64) (acc : List String) (total : I64)
    (b : ByteBuf) (n : I64) : IO (Result StreamError (Pair String Bool)) :=
    if I64.lt n 1
    then do { let _ := ByteBuf.free_own b; read_finish s acc false }
    else read_chunk_text s max acc total n (ByteBuf.to_string_own b n)

#[terminating]
def read_chunk_text (s : FdStream) (max : I64) (acc : List String) (total : I64) (n : I64)
    (p : Pair String ByteBuf) : IO (Result StreamError (Pair String Bool)) :=
    match p {
        Pair.pair text b2 => do {
            let _ := ByteBuf.free_own b2;
            read_chunks s max (List.cons text acc) (total + n)
        },
    }

/// At the budget: a one-byte probe says whether the file continued.
def read_probe (s : FdStream) (acc : List String) : IO (Result StreamError (Pair String Bool)) := do {
    let r <- Stream.read s 1;
    match r {
        Result.err e => read_close_err s e,
        Result.ok buf =>
            match ByteBuf.length_own buf {
                Pair.pair un b =>
                    let n : I64 := U64.to_i64 un in
                    let _ := ByteBuf.free_own b in
                    read_finish s acc (n > 0)
            },
    }
}

#[terminating]
def read_chunks (s : FdStream) (max : I64) (acc : List String) (total : I64) : IO (Result StreamError (Pair String Bool)) := do {
    if I64.lt total max
    then do {
        let room : I64 := max - total;
        let want : I64 := if room < read_chunk_bytes then room else read_chunk_bytes;
        let r <- Stream.read s want;
        match r {
            Result.err e => read_close_err s e,
            Result.ok buf => read_chunk_got s max acc total buf,
        }
    }
    else read_probe s acc
}

/// A read's tool result from `read_up_to`: numbered lines, plus the cap's
/// marker when the probe found more.
def read_content_bounded (id : String) (max : I64) (scan : I64) (w : ReadWindow) (r : Result StreamError (Pair String Bool)) : Content :=
    match r {
        Result.err e => tool_err id e.message,
        Result.ok pr => match pr {
            Pair.pair text more => read_window_content id max scan w text more,
        },
    }

def read_window_content (id : String) (max : I64) (scan : I64) (w : ReadWindow) (text : String) (more : Bool) : Content :=
    let all : List String := Strings.split_on "\n" text in
    let selected : List String := take_lines w.limit (drop_lines w.offset all) in
    let window : List String := take_bytes max selected in
    let body : String := numbered_text_from (w.offset + 1) window in
    let cut_bytes : Bool := Bool.not (List.length window == List.length selected) in
    let unreached : Bool := Bool.and more (Bool.not (I64.lt w.offset (List.length all))) in
    let marker : String := window_marker w max scan more unreached cut_bytes (List.length window) in
    if String.is_empty body then tool_ok id marker
    else tool_ok id (body ++ marker)

/// A write's tool result: `done` on success, the failure as a tool error.
def written_content (id : String) (done : String) (w : Result StreamError Unit) : Content :=
    match w {
        Result.ok _ => tool_ok id done,
        Result.err e => tool_err id e.message
    }

/// The most bytes one read returns. A compiled binary or a giant log
/// otherwise enters the history whole (measured live: a 4 MB read made
/// the next request ~1M tokens and the provider rejected it with 400).
/// Every byte here is re-sent on each later request of the turn, so the
/// cap is a token budget, not a display limit; `offset`/`limit` page.
def read_max_bytes : I64 := 32768

/// How far a paged read scans to reach its offset. Bounded so a huge log
/// cannot make `read {offset: …}` read forever; a marker says when the
/// offset was past it.
def read_scan_bytes : I64 := 2097152

pub def read_run (id : String) (j : Json) : ResultT String IO Content :=
    match ReadArgs.deserialize_json j {
        Result.err e => ResultT.mk (return (Result.ok (tool_err id e))),
        Result.ok args =>
            ResultT.mk (do {
                match Path.of args.path {
                    Result.err e => return (Result.ok (tool_err id (PathError.to_string e))),
                    Result.ok p => do {
                        let max : I64 := read_max_bytes;
                        let w : ReadWindow := read_window_of_json j;
                        let scan : I64 := if I64.lt 0 w.offset then read_scan_bytes else max;
                        let r <- read_up_to p scan;
                        return (Result.ok (read_content_bounded id max scan w r))
                    }
                }
            })
    }

pub def write_run (id : String) (j : Json) : ResultT String IO Content :=
    match WriteArgs.deserialize_json j {
        Result.err e => ResultT.mk (return (Result.ok (tool_err id e))),
        Result.ok args =>
            ResultT.mk (do {
                match Path.of args.path {
                    Result.err e => return (Result.ok (tool_err id (PathError.to_string e))),
                    Result.ok p => do {
                        // A new file in a new directory: create the parents
                        // first (the write alone failed with ENOENT).
                        ensure_parent p;
                        let w <- IO.write_file p args.content;
                        return (Result.ok (written_content id "wrote file" w))
                    }
                }
            })
    }

/// `mkdir -p` the directory `p` sits in, when it has one and it is missing.
def ensure_parent (p : Path) : IO Unit :=
    match Path.parent p {
        Option.none => IO.pure unit,
        Option.some dir => do {
            let there <- IO.is_dir dir;
            if there then IO.pure unit
            else do {
                let _ <- exec_cmd "mkdir" ["-p", Path.to_string dir];
                IO.pure unit
            }
        },
    }

// ── the snippet form (`old_string`/`new_string`) ────────────────────────

/// Replace the FIRST occurrence of `from` with `to`. A missing `from`
/// returns `s` unchanged; callers check `String.count` first. `slice` is
/// `(start, len)` and `drop` is `(count, s)`.
def replace_first (s : String) (from : String) (to : String) : String :=
    match String.byte_index_of s from {
        Option.none => s,
        Option.some i =>
            String.concat (String.slice s 0 i)
                (String.concat to (String.drop (i + String.length from) s)),
    }

/// Replace EVERY non-overlapping occurrence of `from` with `to`.
#[terminating]
def replace_all_go (s : String) (from : String) (to : String) (acc : String) : String :=
    match String.byte_index_of s from {
        Option.none => String.concat acc s,
        Option.some i =>
            let head : String := String.slice s 0 i in
            let rest : String := String.drop (i + String.length from) s in
            replace_all_go rest from to (String.concat acc (String.concat head to)),
    }

/// Replace every non-overlapping occurrence; an empty `from` is a no-op
/// (a zero-width match would otherwise loop forever).
pub def replace_all (s : String) (from : String) (to : String) : String :=
    if String.is_empty from then s else replace_all_go s from to ""

/// The pure snippet edit. `Result.err` is the reason the edit was refused,
/// phrased so the caller can fix it without guessing: a snippet that is
/// absent, or one that names more than one site, is not applied.
pub def snippet_edit (text : String) (old : String) (new : String) (every : Bool)
    : Result String String :=
    if String.is_empty old
    then Result.err "old_string is empty; name the exact text to replace"
    else
        let hits : I64 := String.count text old in
        if hits < 1
        then Result.err "old_string does not appear in the file; read it and copy an exact snippet"
        else if Bool.and (I64.gt hits 1) (Bool.not every)
        then Result.err (String.concat "old_string appears " (String.concat (I64.to_string hits)
            " times; include more surrounding text to make it unique, or pass replace_all: true"))
        else Result.ok (if every then replace_all text old new else replace_first text old new)

/// The line on which the edit landed, for the confirmation. `0` when the
/// snippet is gone by then (a deletion), which simply prints no line.
def hit_line (text : String) (old : String) : I64 :=
    match String.byte_index_of text old {
        Option.none => 0,
        Option.some i => I64.add 1 (String.count (String.slice text 0 i) "\n"),
    }

def snippet_note (line : I64) (old : String) (new : String) : String :=
    let where : String := if I64.lt 0 line then String.concat "line " (I64.to_string line) else "the snippet" in
    String.concat_list ["edited file at ", where, " (", I64.to_string (String.length old),
        " -> ", I64.to_string (String.length new), " bytes)"]

/// Apply a snippet edit to `p`. The match itself is the staleness check:
/// a file changed under the caller either no longer matches or matches a
/// different count, and the reason says which.
def snippet_at (id : String) (p : Path) (j : Json) (old : String) (new : String) : IO (Result String Content) := do {
    let current <- IO.read_file p;
    match current {
        Result.err e => return (Result.ok (tool_err id e.message)),
        Result.ok text =>
            let line : I64 := hit_line text old in
            match snippet_edit text old new (bool_of_key "replace_all" j) {
                Result.err e => return (Result.ok (tool_err id e)),
                Result.ok out => do {
                    let w <- IO.write_file p out;
                    match w {
                        Result.err e => return (Result.ok (tool_err id e.message)),
                        Result.ok _ => return (Result.ok (tool_ok id (snippet_note line old new))),
                    }
                },
            },
    }
}

// ── the whole-file form (`expected_content`/`new_content`) ──────────────

def edit_with_check (id : String) (p : Path) (expected : String) (new_content : String) : IO (Result String Content) := do {
    let current <- IO.read_file p;
    match current {
        Result.err e => return (Result.ok (tool_err id e.message)),
        Result.ok text => edit_if_current id p (String.beq text expected) new_content
    }
}

def edit_if_current (id : String) (p : Path) (current : Bool) (new_content : String) : IO (Result String Content) :=
    if current
    then do {
        let w <- IO.write_file p new_content;
        return (Result.ok (written_content id "edited file" w))
    }
    else return (Result.ok (tool_err id "stale read: file content changed since it was last read"))

/// Both forms behind one tool: the snippet keys win when present, so a
/// caller that passes `old_string`/`new_string` never has to also ship the
/// whole file. Decoding the snippet keys from the RAW json (not through
/// `EditArgs`, whose derived decoder requires every field) is what makes
/// the two forms mutually exclusive instead of one required shape plus
/// `missing field: new_content`.
pub def edit_run (id : String) (j : Json) : ResultT String IO Content :=
    let path : Option String := str_of_key "path" j in
    let snippet : Option (Pair String String) :=
        match str_of_key "old_string" j {
            Option.none => Option.none,
            Option.some old => match str_of_key "new_string" j {
                Option.none => Option.none,
                Option.some new => Option.some (Pair.pair old new),
            },
        } in
    match path {
        Option.none => ResultT.mk (return (Result.ok (tool_err id "edit needs a `path`"))),
        Option.some raw_path =>
            ResultT.mk (match Path.of raw_path {
                Result.err e => return (Result.ok (tool_err id (PathError.to_string e))),
                Result.ok p => match snippet {
                    Option.some pr => match pr {
                        Pair.pair old new => snippet_at id p j old new,
                    },
                    Option.none => match str_of_key "expected_content" j {
                        Option.some expected => match str_of_key "new_content" j {
                            Option.some new => edit_with_check id p expected new,
                            Option.none => return (Result.ok (tool_err id
                                "edit needs `old_string` and `new_string`, or all of `expected_content` and `new_content`")),
                        },
                        Option.none => return (Result.ok (tool_err id
                            "edit needs `old_string` and `new_string`, or all of `expected_content` and `new_content`")),
                    },
                },
            })
    }
