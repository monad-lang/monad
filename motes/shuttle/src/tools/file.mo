/// `read`/`write`/`edit` -- agent-skills.md Phase 2's file tools.
/// `edit`'s stale-read check: the caller must supply the content it
/// last read, compared against the file's CURRENT content before
/// writing, so a write based on a stale read is rejected rather than
/// silently clobbering a concurrent change.
use init::transformers {ResultT}
use shuttle::message_types {Content}
use shuttle::tools::file_args {ReadArgs, WriteArgs, EditArgs}
use json::json {Json, Json.get_object, Json.object_get, Json.get_num, Json.get_num_i64}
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

pub def edit_run (id : String) (j : Json) : ResultT String IO Content :=
    match EditArgs.deserialize_json j {
        Result.err e => ResultT.mk (return (Result.ok (tool_err id e))),
        Result.ok args =>
            ResultT.mk (match Path.of args.path {
                Result.err e => return (Result.ok (tool_err id (PathError.to_string e))),
                Result.ok p => edit_with_check id p args.expected_content args.new_content,
            })
    }
