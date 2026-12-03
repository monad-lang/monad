/// Weaver's session store -- durable transcripts and per-turn model
/// history under `~/.weaver/sessions`.
///
/// `IO.write_file` truncates and there is no append, so each block is a
/// fresh, never-reused file (truncating-create IS append). `index.json`
/// and `meta.json` are small caches rewritten atomically (temp + `mv`);
/// the block files are the source of truth and a stale index rebuilds.
use json::json {
    Json, Json.parse, Json.to_string, Json.make_object_pairs, Json.make_array,
    Json.make_str, Json.make_num_int, Json.make_bool, Json.get_bool,
    Json.get_object, Json.get_array, Json.get_str, Json.get_num, Json.get_num_i64,
    Json.object_get,
}
use std::io {IO.read_file, IO.write_file, IO.is_dir, IO.list_dir, IO.get_env}
use std::path {Path, Path.of, Path.to_string, Path.join, Path.with_suffix, Path.file_name}
use std::process {exec_cmd, process_id}
use std::bench {Bench.now}
use std::bytebuf {ByteBuf, ByteBuf.free_own, ByteBuf.of_string_own}
use std::stream {FdStream, FdStream.open_file, FdStream.append_mode, Stream, StreamError}
use std::map {BTreeMap}
use std::list {List.filter}
use shuttle::session {Session, Session.messages_to_json, Session.messages_of_json}
use shuttle::message {Message}
use shuttle::message_types {Role, Content}
use weaver::text {Text.cut, Text.first_line}
use weaver::place {SessionPlace, Place.same_repo}
use weaver::theme {theme_split_lines}

// ── the in-memory view ────────────────────────────────────────────────
// Absolute line coordinates: `total` counts every line ever appended;
// `tail` is the last `tail_lines`; `page` is at most one older page.

/// What a line means, independent of its text: assistant Markdown is
/// rendered as Markdown, thinking keeps its own color, everything else
/// keeps the prefix classification. Kinds survive persistence (block
/// version 3); a block written before the field existed decodes as
/// plain.
pub type TLineKind {
    line_plain,
    line_markdown,
    line_thinking,
}

/// One rendered transcript line and its role. `user` is true only for the
/// echoed prompt: user styling rides on this flag, not on a `you:` text
/// prefix. Tool/error/diff/hint lines keep their semantic prefixes and are
/// classified by `theme.line_class`; markdown/thinking lines are styled
/// from `kind`, never from a prefix.
pub struct TLine {
    text : String,
    user : Bool,
    /// Hidden unless Ctrl+O shows details: a tool result's full output
    /// or a completed thinking block. Stored either way, so the toggle
    /// is a display filter, not a re-render.
    detail : Bool := false,
    kind : TLineKind := TLineKind.line_plain
}

pub def TLine.plain (s : String) : TLine := { text := s, user := false, detail := false, kind := TLineKind.line_plain }
pub def TLine.user_line (s : String) : TLine := { text := s, user := true, detail := false, kind := TLineKind.line_plain }
pub def TLine.detail_line (s : String) : TLine := { text := s, user := false, detail := true, kind := TLineKind.line_plain }
pub def TLine.markdown_line (s : String) : TLine := { text := s, user := false, detail := false, kind := TLineKind.line_markdown }
pub def TLine.thinking_marker (s : String) : TLine := { text := s, user := false, detail := false, kind := TLineKind.line_thinking }
pub def TLine.thinking_detail (s : String) : TLine := { text := s, user := false, detail := true, kind := TLineKind.line_thinking }

pub struct TranscriptPage {
    start : I64,
    lines : List TLine,
}

pub struct Transcript {
    total : I64,
    tail_start : I64,
    tail : List TLine,
    page : Option TranscriptPage,
    page_error : Option String,
}

/// The sessions root, the session directory, and its bare name (for
/// display, `/resume` and allocating a sibling session on `/clear`).
pub struct StoreState {
    root : Path,
    dir : Path,
    id : String,
}

/// One saved session, as the `/resume` picker lists it: display fields
/// (name/description, already derived-or-overridden by the store) plus
/// the ordering facts. `created` is carried only for the tie-break.
pub struct SessionInfo {
    id : String,
    name : String,
    description : String,
    turns : I64,
    model : String,
    created : I64,
    updated : I64,
    /// Where the session was started; none for sessions saved before
    /// places were recorded.
    place : Option SessionPlace := Option.none,
}

/// Which title `/name` and `/describe` write.
pub type TitleField {
    title_name,
    title_description,
}

pub struct StoreIndexBlock {
    seq : I64,
    start : I64,
    count : I64,
}

pub struct StoreIndex {
    total : I64,
    next_seq : I64,
    blocks : List StoreIndexBlock,
}

pub struct StoreMeta {
    session : Session,
    created : I64,
    updated : I64,
    history_next : I64,
    /// The first history block a resume replays. 1 for an ordinary
    /// session; after a compaction it is the block holding the
    /// rewritten history, and the older blocks stay on disk.
    history_base : I64 := 1,
    /// The last plan-mode assistant text, so `/plan` still shows the
    /// plan after approval, after later turns, and after a resume.
    /// Absent in sessions written before the field existed.
    plan : Option String := Option.none,
    /// The session's display name: the first user message (one line,
    /// byte-capped) unless `/name` set one. Filled at the first meta
    /// write, before compaction can drop the first prompt from history.
    /// Absent in sessions written before the field existed.
    name : Option String := Option.none,
    /// A one-line description: the first assistant text, unless
    /// `/describe` set one. Same fill rules as `name`.
    description : Option String := Option.none,
    /// Where the session was started (`cwd`/`repo` in the JSON). Absent
    /// in sessions written before the field existed.
    place : Option SessionPlace := Option.none,
}

// ── derived session titles ─────────────────────────────────────────────
// The name is the first user message and the description the first
// assistant text; both are captured at the first meta write, because
// compaction can later move `history_base` past the prompt and
// `meta.json` never stores history. `/name` and `/describe` override
// them, and an override is never overwritten by the derivation.

#[partial]
def content_text_go (cs : List Content) (acc : String) : String :=
    match cs {
        List.empty => acc,
        List.cons c rest =>
            match c {
                Content.text s => content_text_go rest (String.concat acc s),
                _ => content_text_go rest acc,
            },
    }

def message_text (m : Message) : String := content_text_go m.content ""

def role_is (target : Role) (r : Role) : Bool :=
    match target {
        Role.system_ => match r { Role.system_ => true, _ => false },
        Role.user => match r { Role.user => true, _ => false },
        Role.assistant => match r { Role.assistant => true, _ => false },
        Role.tool => match r { Role.tool => true, _ => false },
    }

#[partial]
def first_text_role (target : Role) (ms : List Message) : Option String :=
    match ms {
        List.empty => Option.none,
        List.cons m rest =>
            if role_is target m.role
            then
                let t : String := String.trim (message_text m) in
                if String.is_empty t then first_text_role target rest else Option.some t
            else first_text_role target rest,
    }

/// The name a session shows without `/name`: its first user message, one
/// line, byte-capped (the dialog truncates further at render time).
pub def Store.derive_name (s : Session) : Option String :=
    match first_text_role Role.user s.history {
        Option.none => Option.none,
        Option.some t => Option.some (Text.cut 120 (Text.first_line t)),
    }

/// The description a session shows without `/describe`: what the first
/// assistant turn said (its first line, capped), not its last word.
pub def Store.derive_description (s : Session) : Option String :=
    match first_text_role Role.assistant s.history {
        Option.none => Option.none,
        Option.some t => Option.some (Text.cut 160 (Text.first_line t)),
    }

/// Fill whichever title fields are still absent. An explicit value is
/// never overwritten (`/name` is sticky); a cleared one is re-derived on
/// the next write.
pub def Store.fill_title (m : StoreMeta) (s : Session) : StoreMeta :=
    let name : Option String := match m.name {
        Option.some _ => m.name,
        Option.none => Store.derive_name s,
    } in
    let description : Option String := match m.description {
        Option.some _ => m.description,
        Option.none => Store.derive_description s,
    } in
    let m2 : StoreMeta := { m with name := name, description := description } in
    m2

pub def Store.tail_lines : I64 := 512
pub def Store.page_lines : I64 := 512
pub def Store.block_lines : I64 := 256

// ── small list helpers (model.mo has its own; store sits below it) ─────

#[partial]
def list_len (xs : List TLine) : I64 :=
    match xs {
        List.empty => 0,
        List.cons _ rest => 1 + list_len rest,
    }

#[partial]
def take_n (n : I64) (xs : List TLine) : List TLine :=
    if n < 1 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons x rest => List.cons x (take_n (n - 1) rest),
    }

#[partial]
def drop_n (n : I64) (xs : List TLine) : List TLine :=
    if n < 1 then xs
    else match xs {
        List.empty => xs,
        List.cons _ rest => drop_n (n - 1) rest,
    }

#[partial]
def take_last (n : I64) (xs : List TLine) : List TLine :=
    drop_n (list_len xs - n) xs

#[terminating]
def blanks (n : I64) : List TLine :=
    if n < 1 then List.empty else List.cons (TLine.plain "") (blanks (n - 1))

#[terminating]
def pad_left (s : String) (width : I64) : String :=
    let need : I64 := width - String.length s in
    if need < 1 then s else String.concat (String.repeat "0" need) s

pub def Store.clamp (x : I64) (lo : I64) (hi : I64) : I64 :=
    if x < lo then lo else if hi < x then hi else x

def max_i (a : I64) (b : I64) : I64 := if a < b then b else a

def min_i (a : I64) (b : I64) : I64 := if a < b then a else b

// ── the pure Transcript model ─────────────────────────────────────────

pub def Transcript.empty : Transcript :=
    let t : Transcript := { total := 0, tail_start := 0, tail := List.empty, page := Option.none, page_error := Option.none } in
    t

/// The separator row a new block opens with after the first one.
pub def Transcript.next_block (t : Transcript) (lines : List TLine) : List TLine :=
    if t.total > 0 then List.cons (TLine.plain "") lines else lines

/// Lines the tail cap drops move to the END of a loaded page that
/// reaches the tail, so the loaded window stays contiguous: a gap there
/// would read back as blank placeholder lines in the middle of the view.
pub def Transcript.append (t : Transcript) (lines : List TLine) : Transcript :=
    let total2 : I64 := t.total + list_len lines in
    let all : List TLine := List.append t.tail lines in
    let tail2 : List TLine := take_last Store.tail_lines all in
    let dropped : List TLine := take_n (list_len all - list_len tail2) all in
    let page2 : Option TranscriptPage := match t.page {
        Option.none => Option.none,
        Option.some q =>
            if q.start + list_len q.lines == t.tail_start
            then Option.some (mk_page q.start (List.append q.lines dropped))
            else t.page,
    } in
    let t2 : Transcript := { t with total := total2, tail_start := total2 - list_len tail2, tail := tail2, page := page2 } in
    t2

/// An older page that ENDS where the loaded page starts extends it
/// (paging up reads one page at a time, each directly above the last);
/// any other page replaces it. Replacing a contiguous page used to leave
/// a hole between the new page and the tail, painted as blank rows.
pub def Transcript.with_page (t : Transcript) (p : TranscriptPage) : Transcript :=
    let merged : TranscriptPage := match t.page {
        Option.none => p,
        Option.some q =>
            if p.start + list_len p.lines == q.start
            then mk_page p.start (List.append p.lines q.lines)
            else p,
    } in
    let t2 : Transcript := { t with page := Option.some merged, page_error := Option.none } in
    t2

/// Drop the loaded page (End re-pins): memory returns to the tail.
pub def Transcript.drop_page (t : Transcript) : Transcript :=
    let t2 : Transcript := { t with page := Option.none, page_error := Option.none } in
    t2

def page_start (t : Transcript) : I64 :=
    match t.page {
        Option.some p => p.start,
        Option.none => t.tail_start,
    }

def page_end (t : Transcript) : I64 :=
    match t.page {
        Option.some p => p.start + list_len p.lines,
        Option.none => t.tail_start,
    }

def placeholders (a : I64) (b : I64) : List TLine :=
    if Bool.not (a < b) then List.empty else blanks (b - a)

/// The requested absolute range, assembled from the loaded page and tail;
/// indices neither covers become `""` placeholders. O(tail + count).
pub def Transcript.slice (t : Transcript) (start : I64) (count : I64) : List TLine :=
    let s : I64 := Store.clamp start 0 t.total in
    let e : I64 := Store.clamp (start + count) 0 t.total in
    if Bool.not (s < e) then List.empty
    else slice_parts t s e

def slice_parts (t : Transcript) (s : I64) (e : I64) : List TLine :=
    let ps : I64 := page_start t in
    let pe : I64 := page_end t in
    let head : List TLine := placeholders s (min_i e ps) in
    let body : List TLine := page_slice t (max_i s ps) (min_i e pe) in
    let mid : List TLine := placeholders (max_i s pe) (min_i e t.tail_start) in
    let tail : List TLine := tail_slice t (max_i s t.tail_start) e in
    List.append head (List.append body (List.append mid tail))

def page_slice (t : Transcript) (a : I64) (b : I64) : List TLine :=
    match t.page {
        Option.none => List.empty,
        Option.some p =>
            if Bool.not (a < b) then List.empty
            else take_n (b - a) (drop_n (a - p.start) p.lines),
    }

def tail_slice (t : Transcript) (a : I64) (b : I64) : List TLine :=
    if Bool.not (a < b) then List.empty
    else take_n (b - a) (drop_n (a - t.tail_start) t.tail)

// ── JSON codecs ───────────────────────────────────────────────────────

def obj_field (obj : BTreeMap String Json) (name : String) : Result String Json :=
    match Json.object_get name obj {
        Option.some j => Result.ok j,
        Option.none => Result.err (String.concat "store: missing field: " name),
    }

def num_of (j : Json) : Result String I64 :=
    Json.get_num_i64 (Json.get_num j)

def field_i64 (obj : BTreeMap String Json) (name : String) : Result String I64 :=
    match obj_field obj name {
        Result.err e => Result.err e,
        Result.ok j => num_of j,
    }

pub def Store.pad12 (n : I64) : String :=
    pad_left (I64.to_string n) 12

pub def TLine.kind_name (k : TLineKind) : String :=
    match k {
        TLineKind.line_plain => "plain",
        TLineKind.line_markdown => "markdown",
        TLineKind.line_thinking => "thinking",
    }

pub def TLine.kind_of_name (s : String) : TLineKind :=
    if String.beq s "markdown" then TLineKind.line_markdown
    else if String.beq s "thinking" then TLineKind.line_thinking
    else TLineKind.line_plain

/// A block line: `{"text": "...", "user": true|false, "detail": ..., "kind": ...}`.
/// The `user` flag is what keeps the echoed prompt styled without a visible prefix.
def encode_line (l : TLine) : Json :=
    Json.make_object_pairs
        [Pair.pair "text" (Json.make_str l.text),
            Pair.pair "user" (Json.make_bool l.user),
            Pair.pair "detail" (Json.make_bool l.detail),
            Pair.pair "kind" (Json.make_str (TLine.kind_name l.kind))]

pub def Store.encode_block (seq : I64) (start : I64) (lines : List TLine) : Json :=
    Json.make_object_pairs
        [Pair.pair "version" (Json.make_num_int 3),
            Pair.pair "seq" (Json.make_num_int seq),
            Pair.pair "start" (Json.make_num_int start),
            Pair.pair "count" (Json.make_num_int (list_len lines)),
            Pair.pair "lines" (Json.make_array (List.map encode_line lines))]

/// Version-1 blocks stored plain strings with role prefixes; migrating
/// them on read means an old session resumes with the new colors and no
/// prefixes. (Only the FIRST line of an old multiline prompt carried
/// `you:`; the rest become plain, which is all the old format recorded.)
def legacy_line (s : String) : TLine :=
    if String.starts_with "you: " s
    then TLine.user_line (String.drop 5 s)
    else if String.starts_with "user: " s
    then TLine.user_line (String.drop 6 s)
    else if String.starts_with "assistant: " s
    then TLine.plain (String.drop 11 s)
    else TLine.plain s

/// `kind` is optional: a block written before the field existed decodes
/// as plain (v1/v2 sessions keep their old look).
def decode_line_kind (obj : BTreeMap String Json) : TLineKind :=
    match Json.object_get "kind" obj {
        Option.none => TLineKind.line_plain,
        Option.some kj => match Json.get_str kj {
            Result.err _ => TLineKind.line_plain,
            Result.ok s => TLine.kind_of_name s,
        },
    }

def decode_line_user (obj : BTreeMap String Json) (text : String) (kind : TLineKind) : Result String TLine :=
    match Json.object_get "user" obj {
        Option.none => Result.ok ({ text := text, user := false, detail := false, kind := kind } : TLine),
        Option.some uj => match Json.get_bool uj {
            Result.err _ => Result.ok ({ text := text, user := false, detail := false, kind := kind } : TLine),
            Result.ok b => decode_line_detail obj text b kind,
        },
    }

/// `detail` is optional: a block written before the field existed
/// decodes as a normal (shown) line.
def decode_line_detail (obj : BTreeMap String Json) (text : String) (user : Bool) (kind : TLineKind) : Result String TLine :=
    match Json.object_get "detail" obj {
        Option.none => Result.ok ({ text := text, user := user, detail := false, kind := kind } : TLine),
        Option.some dj => match Json.get_bool dj {
            Result.err _ => Result.ok ({ text := text, user := user, detail := false, kind := kind } : TLine),
            Result.ok b =>
                let l : TLine := { text := text, user := user, detail := b, kind := kind } in
                Result.ok l,
        },
    }

def decode_line_obj (obj : BTreeMap String Json) : Result String TLine :=
    match obj_field obj "text" {
        Result.err e => Result.err e,
        Result.ok tj => match Json.get_str tj {
            Result.err e => Result.err e,
            Result.ok text => decode_line_user obj text (decode_line_kind obj),
        },
    }

/// One block line: a v2 object, or a v1 string migrated by prefix.
def decode_line (j : Json) : Result String TLine :=
    match Json.get_str j {
        Result.ok s => Result.ok (legacy_line s),
        Result.err _ => match Json.get_object j {
            Result.err e => Result.err e,
            Result.ok obj => decode_line_obj obj,
        },
    }

#[partial]
def decode_lines (js : List Json) : Result String (List TLine) :=
    match js {
        List.empty => Result.ok List.empty,
        List.cons j rest => decode_lines_head j rest,
    }

#[terminating]
def decode_lines_head (j : Json) (rest : List Json) : Result String (List TLine) :=
    match decode_line j {
        Result.err e => Result.err e,
        Result.ok l => decode_lines_tail l rest,
    }

#[terminating]
def decode_lines_tail (l : TLine) (rest : List Json) : Result String (List TLine) :=
    match decode_lines rest {
        Result.err e => Result.err e,
        Result.ok ss => Result.ok (List.cons l ss),
    }

pub def Store.decode_block (j : Json) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match Json.get_object j {
        Result.err e => Result.err e,
        Result.ok obj => decode_block_seq obj,
    }

def decode_block_seq (obj : BTreeMap String Json) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match field_i64 obj "seq" {
        Result.err e => Result.err e,
        Result.ok seq => decode_block_start obj seq,
    }

def decode_block_start (obj : BTreeMap String Json) (seq : I64) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match field_i64 obj "start" {
        Result.err e => Result.err e,
        Result.ok start => decode_block_lines obj seq start,
    }

def decode_block_lines (obj : BTreeMap String Json) (seq : I64) (start : I64) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match obj_field obj "lines" {
        Result.err e => Result.err e,
        Result.ok lj => decode_block_array seq start lj,
    }

def decode_block_array (seq : I64) (start : I64) (lj : Json) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match Json.get_array lj {
        Result.err e => Result.err e,
        Result.ok js => decode_block_finish seq start js,
    }

def decode_block_finish (seq : I64) (start : I64) (js : List Json) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match decode_lines js {
        Result.err e => Result.err e,
        Result.ok ls => Result.ok (Pair.pair (mk_index_block seq start (list_len ls)) ls),
    }

def mk_index_block (seq : I64) (start : I64) (count : I64) : StoreIndexBlock :=
    let b : StoreIndexBlock := { seq := seq, start := start, count := count } in
    b

pub def Store.empty_index : StoreIndex :=
    let i : StoreIndex := { total := 0, next_seq := 1, blocks := List.empty } in
    i

def encode_index_block (b : StoreIndexBlock) : Json :=
    Json.make_object_pairs
        [Pair.pair "seq" (Json.make_num_int b.seq),
            Pair.pair "start" (Json.make_num_int b.start),
            Pair.pair "count" (Json.make_num_int b.count)]

pub def Store.encode_index (i : StoreIndex) : Json :=
    Json.make_object_pairs
        [Pair.pair "version" (Json.make_num_int 1),
            Pair.pair "total" (Json.make_num_int i.total),
            Pair.pair "next_seq" (Json.make_num_int i.next_seq),
            Pair.pair "blocks" (Json.make_array (List.map encode_index_block i.blocks))]

#[partial]
def decode_index_blocks (js : List Json) : Result String (List StoreIndexBlock) :=
    match js {
        List.empty => Result.ok List.empty,
        List.cons j rest => decode_index_blocks_head j rest,
    }

#[terminating]
def decode_index_blocks_head (j : Json) (rest : List Json) : Result String (List StoreIndexBlock) :=
    match decode_index_block j {
        Result.err e => Result.err e,
        Result.ok b => decode_index_blocks_tail b rest,
    }

#[terminating]
def decode_index_blocks_tail (b : StoreIndexBlock) (rest : List Json) : Result String (List StoreIndexBlock) :=
    match decode_index_blocks rest {
        Result.err e => Result.err e,
        Result.ok bs => Result.ok (List.cons b bs),
    }

def decode_index_block (j : Json) : Result String StoreIndexBlock :=
    match Json.get_object j {
        Result.err e => Result.err e,
        Result.ok obj => decode_index_block_seq obj,
    }

def decode_index_block_seq (obj : BTreeMap String Json) : Result String StoreIndexBlock :=
    match field_i64 obj "seq" {
        Result.err e => Result.err e,
        Result.ok seq => decode_index_block_start obj seq,
    }

def decode_index_block_start (obj : BTreeMap String Json) (seq : I64) : Result String StoreIndexBlock :=
    match field_i64 obj "start" {
        Result.err e => Result.err e,
        Result.ok start => decode_index_block_count obj seq start,
    }

def decode_index_block_count (obj : BTreeMap String Json) (seq : I64) (start : I64) : Result String StoreIndexBlock :=
    match field_i64 obj "count" {
        Result.err e => Result.err e,
        Result.ok count => Result.ok (mk_index_block seq start count),
    }

pub def Store.decode_index (j : Json) : Result String StoreIndex :=
    match Json.get_object j {
        Result.err e => Result.err e,
        Result.ok obj => decode_index_total obj,
    }

def decode_index_total (obj : BTreeMap String Json) : Result String StoreIndex :=
    match field_i64 obj "total" {
        Result.err e => Result.err e,
        Result.ok total => decode_index_next obj total,
    }

def decode_index_next (obj : BTreeMap String Json) (total : I64) : Result String StoreIndex :=
    match field_i64 obj "next_seq" {
        Result.err e => Result.err e,
        Result.ok next_seq => decode_index_array obj total next_seq,
    }

def decode_index_array (obj : BTreeMap String Json) (total : I64) (next_seq : I64) : Result String StoreIndex :=
    match obj_field obj "blocks" {
        Result.err e => Result.err e,
        Result.ok j => decode_index_array_of total next_seq j,
    }

def decode_index_array_of (total : I64) (next_seq : I64) (j : Json) : Result String StoreIndex :=
    match Json.get_array j {
        Result.err e => Result.err e,
        Result.ok js => decode_index_finish total next_seq js,
    }

def decode_index_finish (total : I64) (next_seq : I64) (js : List Json) : Result String StoreIndex :=
    match decode_index_blocks js {
        Result.err e => Result.err e,
        Result.ok bs =>
            let i : StoreIndex := { total := total, next_seq := next_seq, blocks := bs } in
            Result.ok i,
    }

def opt_str_json (p : Option String) : Json :=
    match p {
        Option.none => Json.make_null,
        Option.some s => Json.make_str s,
    }

def place_cwd (p : Option SessionPlace) : Option String :=
    match p {
        Option.none => Option.none,
        Option.some pl => Option.some (Path.to_string pl.cwd),
    }

def place_repo (p : Option SessionPlace) : Option String :=
    match p {
        Option.none => Option.none,
        Option.some pl => Option.some (Path.to_string pl.repo),
    }

/// Both `cwd` and `repo` must decode, or the session has no place.
def decode_meta_place (obj : BTreeMap String Json) : Option SessionPlace :=
    match decode_meta_opt_str "cwd" obj {
        Option.none => Option.none,
        Option.some c => match decode_meta_opt_str "repo" obj {
            Option.none => Option.none,
            Option.some r =>
                let place : SessionPlace := { cwd := Path.path c, repo := Path.path r } in
                Option.some place,
        },
    }

pub def Store.encode_meta (m : StoreMeta) : Json :=
    let inner : Session := m.session in
    let bare : Session := { inner with history := List.empty } in
    Json.make_object_pairs
        [Pair.pair "version" (Json.make_num_int 1),
            Pair.pair "created" (Json.make_num_int m.created),
            Pair.pair "updated" (Json.make_num_int m.updated),
            Pair.pair "history_next" (Json.make_num_int m.history_next),
            Pair.pair "history_base" (Json.make_num_int m.history_base),
            Pair.pair "plan" (opt_str_json m.plan),
            Pair.pair "name" (opt_str_json m.name),
            Pair.pair "description" (opt_str_json m.description),
            Pair.pair "cwd" (opt_str_json (place_cwd m.place)),
            Pair.pair "repo" (opt_str_json (place_repo m.place)),
            Pair.pair "session" (Session.serialize_json bare)]

pub def Store.decode_meta (j : Json) : Result String StoreMeta :=
    match Json.get_object j {
        Result.err e => Result.err e,
        Result.ok obj => decode_meta_created obj,
    }

def decode_meta_created (obj : BTreeMap String Json) : Result String StoreMeta :=
    match field_i64 obj "created" {
        Result.err e => Result.err e,
        Result.ok created => decode_meta_updated obj created,
    }

def decode_meta_updated (obj : BTreeMap String Json) (created : I64) : Result String StoreMeta :=
    match field_i64 obj "updated" {
        Result.err e => Result.err e,
        Result.ok updated => decode_meta_next obj created updated,
    }

def decode_meta_next (obj : BTreeMap String Json) (created : I64) (updated : I64) : Result String StoreMeta :=
    match field_i64 obj "history_next" {
        Result.err e => Result.err e,
        Result.ok next => decode_meta_base obj created updated next,
    }

/// `history_base` is optional: a session written before the field
/// existed replays from block 1.
def decode_meta_base (obj : BTreeMap String Json) (created : I64) (updated : I64) (next : I64) : Result String StoreMeta :=
    match Json.object_get "history_base" obj {
        Option.none => decode_meta_session obj created updated next 1i64,
        Option.some bj => match Json.get_num_i64 (Json.get_num bj) {
            Result.err _ => decode_meta_session obj created updated next 1i64,
            Result.ok b => decode_meta_session obj created updated next b,
        },
    }

def decode_meta_session (obj : BTreeMap String Json) (created : I64) (updated : I64) (next : I64) (base : I64) : Result String StoreMeta :=
    match obj_field obj "session" {
        Result.err e => Result.err e,
        Result.ok sj => decode_meta_finish obj sj created updated next base,
    }

/// Optional string fields (`plan`, `name`, `description`): anything but
/// a non-empty string (absent, null, malformed) decodes as none -- they
/// are display state, never load-bearing.
def decode_meta_opt_str (key : String) (obj : BTreeMap String Json) : Option String :=
    match Json.object_get key obj {
        Option.none => Option.none,
        Option.some pj =>
            match Json.get_str pj {
                Result.ok s => if String.is_empty s then Option.none else Option.some s,
                Result.err _ => Option.none,
            },
    }

def decode_meta_finish (obj : BTreeMap String Json) (sj : Json) (created : I64) (updated : I64) (next : I64) (base : I64) : Result String StoreMeta :=
    match Session.deserialize_json sj {
        Result.err e => Result.err e,
        Result.ok s =>
            let plan : Option String := decode_meta_opt_str "plan" obj in
            let name : Option String := decode_meta_opt_str "name" obj in
            let description : Option String := decode_meta_opt_str "description" obj in
            let place : Option SessionPlace := decode_meta_place obj in
            let m : StoreMeta := { session := s, created := created, updated := updated, history_next := next, history_base := base, plan := plan, name := name, description := description, place := place } in
            Result.ok m,
    }

// ── paths ─────────────────────────────────────────────────────────────

/// `WEAVER_SESSION_ROOT` wins, then `$HOME/.weaver/sessions`; both are
/// validated paths, and an empty value is the same as unset.
pub def Store.root_of (override : Option String) (home : Option String) : Option Path :=
    match non_empty override {
        Option.some o => path_or_none o,
        Option.none => match non_empty home {
            Option.none => Option.none,
            Option.some h => home_root h,
        },
    }

def non_empty (o : Option String) : Option String :=
    match o {
        Option.none => Option.none,
        Option.some s => if String.is_empty s then Option.none else Option.some s,
    }

def path_or_none (s : String) : Option Path :=
    match Path.of s {
        Result.err _ => Option.none,
        Result.ok p => Option.some p,
    }

def home_root (h : String) : Option Path :=
    match Path.of h {
        Result.err _ => Option.none,
        Result.ok hp => home_sub hp,
    }

def home_sub (hp : Path) : Option Path :=
    match Path.of ".weaver/sessions" {
        Result.err _ => Option.none,
        Result.ok sub => Option.some (Path.join hp sub),
    }

pub def Store.session_dir (root : Path) (id : String) : Path :=
    Path.join root (Path.path id)

pub def Store.child (dir : Path) (name : String) : Path :=
    Path.join dir (Path.path name)

/// The last path component; for a session directory that is its id.
pub def Store.base_name (p : Path) : String :=
    Path.file_name p

/// Split a line block into `block_lines` chunks (none for empty input).
#[partial]
pub def Store.chunks (lines : List TLine) : List (List TLine) :=
    match lines {
        List.empty => List.empty,
        List.cons _ _ => List.cons (take_n Store.block_lines lines) (chunks_rest (drop_n Store.block_lines lines)),
    }

#[partial]
def chunks_rest (lines : List TLine) : List (List TLine) :=
    Store.chunks lines

// ── IO: root and sessions ─────────────────────────────────────────────

pub def Store.sessions_root : IO (Option Path) := do {
    let o <- IO.get_env "WEAVER_SESSION_ROOT";
    let h <- IO.get_env "HOME";
    return (Store.root_of o h)
}

def mkdir_p (p : Path) : IO Unit := do {
    let _ <- exec_cmd "mkdir" ["-p", Path.to_string p];
    return unit
}

/// `IO.write_file` reports its own failure now; the read-back still
/// guards a short or silently truncated write.
def write_verified (p : Path) (text : String) : IO Bool := do {
    let w <- IO.write_file p text;
    match w {
        Result.err _ => IO.pure false,
        Result.ok _ => read_back p text,
    }
}

def read_back (p : Path) (text : String) : IO Bool := do {
    let r <- IO.read_file p;
    match r {
        Result.err _ => IO.pure false,
        Result.ok back => IO.pure (back == text),
    }
}

/// Data first, cache second: `mv` makes the replacement atomic. The temp
/// name carries the pid, so two weavers writing one file (a shared plan
/// repo) never share a temp file.
def write_atomic (p : Path) (text : String) : IO Bool := do {
    let tmp : Path := Path.with_suffix p (String.concat "." (String.concat (I64.to_string process_id) ".tmp"));
    let ok <- write_verified tmp text;
    if Bool.not ok then IO.pure false
    else do {
        let rc <- exec_cmd "mv" ["-f", Path.to_string tmp, Path.to_string p];
        return (rc == 0)
    }
}

/// The store's atomic write, for files outside a session (plan files).
pub def Store.write_atomic_at (p : Path) (text : String) : IO Bool :=
    write_atomic p text

pub def Store.ensure_root (root : Path) : IO Bool := do {
    mkdir_p root;
    let there <- IO.is_dir root;
    if Bool.not there then IO.pure false
    else do {
        let probe : Path := Store.child root (String.concat ".probe-" (I64.to_string process_id));
        let ok <- write_verified probe "ok";
        let _ <- exec_cmd "rm" ["-f", Path.to_string probe];
        return ok
    }
}

#[terminating]
def free_id (root : Path) (base : String) (n : I64) : IO String := do {
    let id : String := if n < 1 then base else String.concat base (String.concat "-" (I64.to_string (n + 1)));
    let taken <- IO.is_dir (Store.session_dir root id);
    if Bool.not taken then IO.pure id else free_id root base (n + 1)
}

def transcript_dir (dir : Path) : Path := Store.child dir "transcript"

def history_dir (dir : Path) : Path := Store.child dir "history"

/// The session's disposable workspace (`weaver.md` scratch): the agent may
/// create, run and delete anything there. Lexical, not a sandbox.
def scratch_dir (dir : Path) : Path := Store.child dir "scratch"

/// The scratch path when persistence is on; none in a degraded run.
pub def Store.scratch_of (s : Option StoreState) : Option Path :=
    match s {
        Option.none => Option.none,
        Option.some st => Option.some (scratch_dir st.dir),
    }

/// Create the scratch dir if it is missing (a session saved before it
/// existed, or one whose `mkdir` failed). Idempotent.
pub def Store.ensure_scratch (dir : Path) : IO Bool := do {
    mkdir_p (scratch_dir dir);
    IO.is_dir (scratch_dir dir)
}

def index_path (dir : Path) : Path := Store.child (transcript_dir dir) "index.json"

def meta_path (dir : Path) : Path := Store.child dir "meta.json"

/// The in-flight streamed output of the running turn (append-only).
pub def Store.live_path (dir : Path) : Path := Store.child dir "live.txt"

// ── live streamed output (per-chunk durability) ───────────────────────

def close_chunk (s : FdStream) (buf : ByteBuf) : IO Unit := do {
    let _ := ByteBuf.free_own buf;
    Stream.close s
}

def write_chunk_to (opened : Result StreamError FdStream) (text : String) : IO Unit :=
    match opened {
        Result.err _ => IO.pure unit,
        Result.ok s => do {
            let buf := ByteBuf.of_string_own text;
            let _ <- Stream.write s buf;
            close_chunk s buf
        },
    }

/// Append one streamed fragment; O(1) (the native opens `live.txt` with
/// `O_APPEND`). A write failure drops the fragment -- the turn's final
/// block is the durable record.
pub def Store.append_chunk (st : StoreState) (text : String) : IO Unit := do {
    let opened <- FdStream.open_file (Store.live_path st.dir) FdStream.append_mode;
    write_chunk_to opened text
}

pub def Store.read_live (st : StoreState) : IO (Option String) := do {
    let r <- IO.read_file (Store.live_path st.dir);
    match r {
        Result.err _ => IO.pure Option.none,
        Result.ok text => if String.is_empty text then IO.pure Option.none else IO.pure (Option.some text),
    }
}

/// Append a fragment to a named aux file (`thinking.txt`, ...): the
/// same O(1) seam as `append_chunk`.
pub def Store.append_named (st : StoreState) (name : String) (text : String) : IO Unit := do {
    let opened <- FdStream.open_file (Store.child st.dir name) FdStream.append_mode;
    write_chunk_to opened text
}

// ── prompt history ──────────────────────────────────────────────────────

/// The session's submitted lines, one JSON string per line, oldest
/// first: what Up recalls after a resume.
pub def Store.prompts_file : String := "prompts.jsonl"

/// How many lines a resume recalls (the prompt's own history cap).
pub def Store.prompts_cap : I64 := 200

/// Append one submitted line. A JSON string per line keeps a multi-line
/// prompt whole.
pub def Store.append_prompt (st : StoreState) (text : String) : IO Unit :=
    Store.append_named st Store.prompts_file (String.concat (Json.to_string (Json.make_str text)) "\n")

/// The recorded lines, newest first and capped; none when the session has
/// no file (it predates this record) or a line does not decode.
pub def Store.read_prompts (st : StoreState) : IO (List String) := do {
    let r <- Store.read_named st Store.prompts_file;
    match r {
        Option.none => IO.pure List.empty,
        Option.some text => IO.pure (newest_prompts (theme_split_lines text) List.empty),
    }
}

/// Oldest-first lines folded into a newest-first list of their strings.
#[partial]
def newest_prompts (lines : List String) (acc : List String) : List String :=
    match lines {
        List.empty => cap_prompts acc Store.prompts_cap,
        List.cons l rest => match Json.parse l {
            Result.ok j => match Json.get_str j {
                Result.ok s => newest_prompts rest (List.cons s acc),
                Result.err _ => newest_prompts rest acc,
            },
            Result.err _ => newest_prompts rest acc,
        },
    }

#[partial]
def cap_prompts (xs : List String) (n : I64) : List String :=
    if n < 1 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons x rest => List.cons x (cap_prompts rest (n - 1)),
    }

/// The fallback for a session with no prompt record: the text the user
/// sent, newest first. Tool results, notes weaver itself posted (they
/// open with `[`, like the compaction summary) and empty texts are not
/// prompts.
pub def Store.prompts_of_history (history : List Message) : List String :=
    cap_prompts (history_prompts history List.empty) Store.prompts_cap

#[partial]
def history_prompts (ms : List Message) (acc : List String) : List String :=
    match ms {
        List.empty => acc,
        List.cons m rest => match m.role {
            Role.user => history_prompts rest (user_texts m.content acc),
            _ => history_prompts rest acc,
        },
    }

#[partial]
def user_texts (cs : List Content) (acc : List String) : List String :=
    match cs {
        List.empty => acc,
        List.cons c rest => match c {
            Content.text t =>
                let s : String := String.trim t in
                if Bool.or (String.is_empty s) (String.starts_with "[" s) then user_texts rest acc
                else user_texts rest (List.cons t acc),
            _ => user_texts rest acc,
        },
    }

/// Replace a named aux file wholesale (`activity.txt` holds only the
/// latest event).
pub def Store.write_named (st : StoreState) (name : String) (text : String) : IO Unit := do {
    let _ <- IO.write_file (Store.child st.dir name) text;
    IO.pure unit
}

pub def Store.read_named (st : StoreState) (name : String) : IO (Option String) := do {
    let r <- IO.read_file (Store.child st.dir name);
    match r {
        Result.err _ => IO.pure Option.none,
        Result.ok text => if String.is_empty text then IO.pure Option.none else IO.pure (Option.some text),
    }
}

/// The new suffix of a named file since `offset`, plus the new offset.
/// A file shorter than `offset` was truncated for a new turn, so the
/// whole content is the delta and the offset restarts there.
pub def Store.read_named_from (st : StoreState) (name : String) (offset : I64) : IO (Pair String I64) := do {
    let r <- IO.read_file (Store.child st.dir name);
    match r {
        Result.err _ => IO.pure (Pair.pair "" offset),
        Result.ok text => do {
            let len : I64 := String.length text;
            if I64.gt offset len
            then IO.pure (Pair.pair text len)
            else do {
                let n : I64 := len - offset;
                let fresh : String := if n < 1i64 then "" else String.slice text offset n;
                IO.pure (Pair.pair fresh len)
            }
        }
    }
}

pub def Store.read_live_from (st : StoreState) (offset : I64) : IO (Pair String I64) :=
    Store.read_named_from st "live.txt" offset

pub def Store.discard_live (st : StoreState) : IO Unit :=
    Store.discard_named st "live.txt"

/// Remove one aux turn file (the live/thinking/activity feed).
pub def Store.discard_named (st : StoreState) (name : String) : IO Unit := do {
    let _ <- exec_cmd "rm" ["-f", Path.to_string (Store.child st.dir name)];
    return unit
}

def block_path (dir : Path) (seq : I64) : Path :=
    Store.child (transcript_dir dir) (String.concat (Store.pad12 seq) ".json")

def history_path (dir : Path) (seq : I64) : Path :=
    Store.child (history_dir dir) (String.concat (Store.pad12 seq) ".json")

def meta_of (place : Option SessionPlace) (s : Session) (created : I64) (updated : I64) (next : I64) : StoreMeta :=
    let m : StoreMeta := { session := s, created := created, updated := updated, history_next := next, history_base := 1i64, plan := Option.none,
        name := Option.none, description := Option.none, place := place } in
    Store.fill_title m s

def state_of (root : Path) (dir : Path) (id : String) : StoreState :=
    let st : StoreState := { root := root, dir := dir, id := id } in
    st

def write_meta_at (dir : Path) (m : StoreMeta) : IO Bool :=
    write_atomic (meta_path dir) (Json.to_string (Store.encode_meta m))

pub def Store.read_meta (dir : Path) : IO (Result String StoreMeta) := do {
    let r <- IO.read_file (meta_path dir);
    match r {
        Result.err _ => IO.pure (Result.err "session meta is missing"),
        Result.ok text => IO.pure (meta_from_text text),
    }
}

def meta_from_text (text : String) : Result String StoreMeta :=
    match Json.parse text {
        Result.err _ => Result.err "session meta is not valid JSON",
        Result.ok j => Store.decode_meta j,
    }

/// The plan last captured for this session (none when there is none or
/// the meta cannot be read -- `/plan` simply falls back to history).
pub def Store.read_plan (dir : Path) : IO (Option String) := do {
    let r <- Store.read_meta dir;
    match r {
        Result.err _ => IO.pure Option.none,
        Result.ok m => IO.pure m.plan,
    }
}

/// Persist the plan-mode assistant text. A failure is reported to the
/// caller but never blocks the turn: the plan is display state.
pub def Store.write_plan (dir : Path) (p : String) : IO (Result String Unit) := do {
    let meta_r <- Store.read_meta dir;
    match meta_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok m => do {
            let now <- Bench.now;
            let m2 : StoreMeta := { m with plan := Option.some p, updated := now };
            let ok <- write_meta_at dir m2;
            if ok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the session meta")
        }
    }
}

/// A session's child directories must exist before anything is written:
/// `mkdir` failures are otherwise silent, leaving a directory that fails
/// every later read.
def dirs_ready (dir : Path) : IO Bool := do {
    let t <- IO.is_dir (transcript_dir dir);
    let h <- IO.is_dir (history_dir dir);
    let s <- IO.is_dir (scratch_dir dir);
    return (Bool.and t (Bool.and h s))
}

def init_session_at (root : Path) (dir : Path) (id : String) (place : Option SessionPlace) (s : Session) : IO (Result String StoreState) := do {
    let now <- Bench.now;
    let mok <- write_meta_at dir (meta_of place s now now 1);
    let iok <- write_atomic (index_path dir) (Json.to_string (Store.encode_index Store.empty_index));
    if Bool.and mok iok
    then IO.pure (Result.ok (state_of root dir id))
    else IO.pure (Result.err "could not initialise the session")
}

/// `place` is where the session runs (`--continue` resumes per repo).
pub def Store.new_session (root : Path) (place : Option SessionPlace) (s : Session) : IO (Result String StoreState) := do {
    let ok <- Store.ensure_root root;
    if Bool.not ok then IO.pure (Result.err "session root is not writable")
    else do {
        let base : String := String.concat "s-" (I64.to_string process_id);
        let id <- free_id root base 0;
        let dir : Path := Store.session_dir root id;
        mkdir_p (transcript_dir dir);
        mkdir_p (history_dir dir);
        mkdir_p (scratch_dir dir);
        let _ <- exec_cmd "chmod" ["700", Path.to_string dir];
        let ready <- dirs_ready dir;
        if Bool.not ready
        then IO.pure (Result.err "could not create the session directory")
        else init_session_at root dir id place s
    }
}

/// A shuttle JSON checkpoint becomes a new session directory whose first
/// history block is the loaded transcript.
pub def Store.import_session (root : Path) (place : Option SessionPlace) (s : Session) : IO (Result String StoreState) := do {
    let r <- Store.new_session root place s;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok st => import_into st place s,
    }
}

def import_into (st : StoreState) (place : Option SessionPlace) (s : Session) : IO (Result String StoreState) := do {
    let p : Path := history_path st.dir 1;
    let ok <- write_verified p (Json.to_string (Session.messages_to_json s.history));
    if Bool.not ok then IO.pure (Result.err "could not write imported history")
    else do {
        let now <- Bench.now;
        let mok <- write_meta_at st.dir (meta_of place s now now 2);
        if mok then IO.pure (Result.ok st) else IO.pure (Result.err "could not write the session meta")
    }
}

// ── IO: transcript index ──────────────────────────────────────────────

def is_block_name (name : String) : Bool :=
    Bool.and (String.ends_with name ".json") (Bool.not (name == "index.json"))

#[partial]
def count_blocks (names : List Path) : I64 :=
    match names {
        List.empty => 0,
        List.cons n rest => if is_block_name (Path.file_name n) then 1 + count_blocks rest else count_blocks rest,
    }

def index_from_text (text : String) : Option StoreIndex :=
    match Json.parse text {
        Result.err _ => Option.none,
        Result.ok j => match Store.decode_index j {
            Result.err _ => Option.none,
            Result.ok i => Option.some i,
        },
    }

#[partial]
def reverse_blocks (bs : List StoreIndexBlock) (acc : List StoreIndexBlock) : List StoreIndexBlock :=
    match bs {
        List.empty => acc,
        List.cons b rest => reverse_blocks rest (List.cons b acc),
    }

/// Walk the sorted block names, accepting a contiguous run whose `seq`
/// and `start` agree; the first torn/missing block ends the run.
#[partial]
def rebuild_go (names : List Path) (seq : I64) (at : I64) (acc : List StoreIndexBlock) : IO StoreIndex :=
    match names {
        List.empty => IO.pure (rebuilt at seq acc),
        List.cons n rest =>
            if Bool.not (is_block_name (Path.file_name n)) then rebuild_go rest seq at acc
            else do {
                let r <- IO.read_file n;
                match r {
                    Result.err _ => IO.pure (rebuilt at seq acc),
                    Result.ok text => match Json.parse text {
                        Result.err _ => IO.pure (rebuilt at seq acc),
                        Result.ok j => match Store.decode_block j {
                            Result.err _ => IO.pure (rebuilt at seq acc),
                            Result.ok pr => match pr {
                                Pair.pair b lines =>
                                    if Bool.and (b.seq == seq) (b.start == at)
                                    then rebuild_go rest (seq + 1) (at + b.count) (List.cons b acc)
                                    else IO.pure (rebuilt at seq acc),
                            },
                        },
                    },
                }
            },
    }

def rebuilt (total : I64) (next_seq : I64) (acc : List StoreIndexBlock) : StoreIndex :=
    let blocks : List StoreIndexBlock := reverse_blocks acc List.empty in
    let i : StoreIndex := { total := total, next_seq := next_seq, blocks := blocks } in
    i

def rebuild_index (dir : Path) : IO StoreIndex := do {
    let tdir : Path := transcript_dir dir;
    let there <- IO.is_dir tdir;
    if Bool.not there
    then IO.pure Store.empty_index
    else do {
        let names <- IO.list_dir tdir;
        let idx <- rebuild_go names 1 0 List.empty;
        let _ <- write_atomic (index_path dir) (Json.to_string (Store.encode_index idx));
        return idx
    }
}

/// The cached index when it parses; rebuilds from the block files when it
/// does not. Callers compare block counts themselves (`checked_index`).
pub def Store.read_index (dir : Path) : IO (Result String StoreIndex) := do {
    let r <- IO.read_file (index_path dir);
    match r {
        Result.err _ => rebuild_ok dir,
        Result.ok text => match index_from_text text {
            Option.some idx => IO.pure (Result.ok idx),
            Option.none => rebuild_ok dir,
        },
    }
}

def rebuild_ok (dir : Path) : IO (Result String StoreIndex) := do {
    let idx <- rebuild_index dir;
    return (Result.ok idx)
}

/// The index with its block count verified against the directory; used at
/// startup and before page reads, where a stale cache would show wrong
/// lines. O(entries in the transcript dir), not O(bytes).
pub def Store.checked_index (dir : Path) : IO (Result String StoreIndex) := do {
    let idx_r <- Store.read_index dir;
    match idx_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok idx => check_index dir idx,
    }
}

def check_index (dir : Path) (idx : StoreIndex) : IO (Result String StoreIndex) := do {
    let tdir : Path := transcript_dir dir;
    let there <- IO.is_dir tdir;
    if Bool.not there
    then rebuild_ok dir
    else do {
        let names <- IO.list_dir tdir;
        if count_blocks names == (idx.next_seq - 1)
        then IO.pure (Result.ok idx)
        else rebuild_ok dir
    }
}

// ── IO: appending and reading ─────────────────────────────────────────

#[partial]
def write_chunks (dir : Path) (seq : I64) (at : I64) (chunks : List (List TLine)) : IO (Result String (List StoreIndexBlock)) :=
    match chunks {
        List.empty => IO.pure (Result.ok List.empty),
        List.cons c rest => do {
            let p : Path := block_path dir seq;
            let ok <- write_verified p (Json.to_string (Store.encode_block seq at c));
            if Bool.not ok then IO.pure (Result.err (String.concat "could not write " (Path.to_string p)))
            else do {
                let r <- write_chunks dir (seq + 1) (at + list_len c) rest;
                match r {
                    Result.err e => IO.pure (Result.err e),
                    Result.ok bs => IO.pure (Result.ok (List.cons (mk_index_block seq at (list_len c)) bs)),
                }
            }
        },
    }

pub def Store.append_transcript (dir : Path) (start : I64) (lines : List TLine) : IO (Result String Unit) := do {
    let idx_r <- Store.read_index dir;
    match idx_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok idx =>
            if idx.total == start
            then do {
                let r <- write_chunks dir idx.next_seq idx.total (Store.chunks lines);
                match r {
                    Result.err e => IO.pure (Result.err e),
                    Result.ok added => finish_append dir idx added lines,
                }
            }
            else IO.pure (Result.err "transcript log out of sync"),
    }
}

def next_index (idx : StoreIndex) (added : List StoreIndexBlock) (lines : List TLine) : StoreIndex :=
    let idx2 : StoreIndex := { idx with total := idx.total + list_len lines, next_seq := idx.next_seq + List.length added, blocks := List.append idx.blocks added } in
    idx2

def finish_append (dir : Path) (idx : StoreIndex) (added : List StoreIndexBlock) (lines : List TLine) : IO (Result String Unit) := do {
    let idx2 : StoreIndex := next_index idx added lines;
    let ok <- write_atomic (index_path dir) (Json.to_string (Store.encode_index idx2));
    if ok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the transcript index")
}

/// Append a startup note (a model/crash warning) to BOTH the store and
/// the in-memory transcript. An in-memory-only note left the model's
/// total ahead of the index, so every later append failed with
/// "transcript log out of sync" and persistence stayed off for the
/// session. On a store failure the note is dropped rather than
/// desynchronizing the transcript; the next append surfaces the
/// degradation.
pub def Store.append_note (s : StoreState) (tr : Transcript) (lines : List TLine) : IO Transcript := do {
    let block : List TLine := Transcript.next_block tr lines;
    let total : I64 := tr.total;
    let r <- Store.append_transcript s.dir total block;
    return (match r {
        Result.err _ => tr,
        Result.ok _ => Transcript.append tr block,
    })
}

#[partial]
def wanted_blocks (bs : List StoreIndexBlock) (s : I64) (e : I64) : List StoreIndexBlock :=
    match bs {
        List.empty => List.empty,
        List.cons b rest =>
            if Bool.and (b.start < e) ((b.start + b.count) > s)
            then List.cons b (wanted_blocks rest s e)
            else wanted_blocks rest s e,
    }

#[partial]
def read_wanted (dir : Path) (bs : List StoreIndexBlock) (s : I64) (e : I64) (acc : List TLine) : IO (Result String (List TLine)) :=
    match bs {
        List.empty => IO.pure (Result.ok acc),
        List.cons b rest => do {
            let r <- IO.read_file (block_path dir b.seq);
            match r {
                Result.err e0 => IO.pure (Result.err (String.concat "could not read a transcript block: " e0.message)),
                Result.ok text => match Store.decode_block_of_text text {
                    Result.err e0 => IO.pure (Result.err e0),
                    Result.ok pr => match pr {
                        Pair.pair meta lines =>
                            let bs0 : I64 := max_i s meta.start in
                            let be0 : I64 := min_i e (meta.start + meta.count) in
                            let part : List TLine :=
                                if be0 - bs0 > 0 then take_n (be0 - bs0) (drop_n (bs0 - meta.start) lines) else List.empty in
                            read_wanted dir rest s e (List.append acc part),
                    },
                },
            }
        },
    }

pub def Store.read_page (dir : Path) (start : I64) (count : I64) : IO (Result String TranscriptPage) := do {
    let idx_r <- Store.checked_index dir;
    match idx_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok idx => read_page_idx dir idx start count,
    }
}

def read_page_idx (dir : Path) (idx : StoreIndex) (start : I64) (count : I64) : IO (Result String TranscriptPage) := do {
    let total : I64 := idx.total;
    let s : I64 := Store.clamp start 0 total;
    let e : I64 := Store.clamp (start + count) 0 total;
    if Bool.not (s < e)
    then IO.pure (Result.ok (mk_page s List.empty))
    else do {
        let r <- read_wanted dir (wanted_blocks idx.blocks s e) s e List.empty;
        match r {
            Result.err e0 => IO.pure (Result.err e0),
            Result.ok lines => IO.pure (Result.ok (mk_page s lines)),
        }
    }
}

def mk_page (start : I64) (lines : List TLine) : TranscriptPage :=
    let p : TranscriptPage := { start := start, lines := lines } in
    p

def transcript_of (total : I64) (start : I64) (lines : List TLine) : Transcript :=
    let t : Transcript := { total := total, tail_start := start, tail := lines, page := Option.none, page_error := Option.none } in
    t

/// The tail a fresh model starts with: the last `tail_lines` lines.
pub def Store.startup_transcript (dir : Path) : IO Transcript := do {
    let idx_r <- Store.checked_index dir;
    match idx_r {
        Result.err _ => IO.pure Transcript.empty,
        Result.ok idx => startup_of dir idx,
    }
}

def startup_of (dir : Path) (idx : StoreIndex) : IO Transcript := do {
    let total : I64 := idx.total;
    let n : I64 := min_i total Store.tail_lines;
    let s : I64 := max_i 0 (total - n);
    let page_r <- Store.read_page dir s n;
    match page_r {
        Result.err _ => IO.pure Transcript.empty,
        Result.ok p => IO.pure (transcript_of total s p.lines),
    }
}

// ── IO: history and metadata ──────────────────────────────────────────

/// The COMMITTED history prefix: seq 1 .. history_next-1. A missing or
/// unparsable block ends the run (a hole would pair a tool result with
/// the wrong call), and a block at `history_next` is an uncommitted
/// write from a crash -- ignored so its messages cannot be resurrected.
#[terminating]
def load_history_seq (hdir : Path) (seq : I64) (limit : I64) (acc : List Message) : IO (Result String (List Message)) :=
    if Bool.not (seq < limit)
    then IO.pure (Result.ok acc)
    else do {
        let r <- IO.read_file (Store.child hdir (String.concat (Store.pad12 seq) ".json"));
        match r {
            Result.err _ => IO.pure (Result.ok acc),
            Result.ok text => match messages_from_text text {
                Result.err _ => IO.pure (Result.ok acc),
                Result.ok ms => load_history_seq hdir (seq + 1) limit (List.append acc ms),
            },
        }
    }

def messages_from_text (text : String) : Result String (List Message) :=
    match Json.parse text {
        Result.err _ => Result.err "history block is not valid JSON",
        Result.ok j => Session.messages_of_json j,
    }

def session_with_history (s : Session) (ms : List Message) : Session :=
    let s2 : Session := { s with history := ms } in
    s2

pub def Store.load_session (dir : Path) : IO (Result String Session) := do {
    let r <- Store.load_session_base dir;
    return (match r {
        Result.err e => Result.err e,
        Result.ok pr => match pr { Pair.pair s _ => Result.ok s },
    })
}

/// The loaded session AND the block its history starts at. A resume-time
/// fold has to name that block in its digest pointer (`Fold.fold_session`),
/// and only the meta knows it: after a compaction `history_base > 1`.
pub def Store.load_session_base (dir : Path) : IO (Result String (Pair Session I64)) := do {
    let meta_r <- Store.read_meta dir;
    match meta_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok m => load_session_meta dir m,
    }
}

def load_session_meta (dir : Path) (m : StoreMeta) : IO (Result String (Pair Session I64)) := do {
    let hdir : Path := history_dir dir;
    let there <- IO.is_dir hdir;
    if Bool.not there
    then IO.pure (Result.ok (Pair.pair (session_with_history m.session List.empty) 1i64))
    else do {
        let start : I64 := if m.history_base < 1i64 then 1i64 else m.history_base;
        let hist_r <- load_history_seq hdir start m.history_next List.empty;
        match hist_r {
            Result.err e => IO.pure (Result.err e),
            Result.ok ms => IO.pure (Result.ok (Pair.pair (session_with_history m.session ms) start)),
        }
    }
}

def meta_updated (m : StoreMeta) (s : Session) (now : I64) : StoreMeta :=
    let m1 : StoreMeta := Store.fill_title m s in
    let m2 : StoreMeta := { m1 with session := s, updated := now } in
    m2

pub def Store.update_meta (dir : Path) (s : Session) : IO (Result String Unit) := do {
    let meta_r <- Store.read_meta dir;
    match meta_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok m => update_meta_of dir m s,
    }
}

def update_meta_of (dir : Path) (m : StoreMeta) (s : Session) : IO (Result String Unit) := do {
    let now <- Bench.now;
    let m2 : StoreMeta := meta_updated m s now;
    let ok <- write_meta_at dir m2;
    if ok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the session meta")
}

/// One successful turn: transcript blocks, then the history delta, then
/// the meta cache (the block files are the truth).
pub def Store.record_turn (st : StoreState) (s : Session) (delta : List Message) (tstart : I64) (tlines : List TLine) : IO (Result String Unit) := do {
    let ar <- Store.append_transcript st.dir tstart tlines;
    match ar {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => Store.record_history st s delta,
    }
}

/// The history half alone -- dumb mode has no transcript blocks.
pub def Store.record_history (st : StoreState) (s : Session) (delta : List Message) : IO (Result String Unit) :=
    if list_msg_len delta < 1
    then Store.update_meta st.dir s
    else do {
        let meta_r <- Store.read_meta st.dir;
        match meta_r {
            Result.err e => IO.pure (Result.err e),
            Result.ok m => record_turn_meta st s delta m,
        }
    }

def meta_next (m : StoreMeta) (s : Session) (now : I64) (next : I64) : StoreMeta :=
    let m1 : StoreMeta := Store.fill_title m s in
    let m2 : StoreMeta := { m1 with session := s, updated := now, history_next := next } in
    m2

def record_turn_meta (st : StoreState) (s : Session) (delta : List Message) (m : StoreMeta) : IO (Result String Unit) := do {
    let p : Path := history_path st.dir m.history_next;
    let ok <- write_verified p (Json.to_string (Session.messages_to_json delta));
    if Bool.not ok then IO.pure (Result.err "could not write the history block")
    else do {
        let now <- Bench.now;
        let m2 : StoreMeta := meta_next m s now (m.history_next + 1);
        let wok <- write_meta_at st.dir m2;
        if wok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the session meta")
    }
}

/// Commit a compacted history: the rewritten list lands as ONE block at
/// `history_next`, and the meta's `history_base` moves to it, so a resume
/// replays only from here (the older blocks stay on disk, out of reach).
pub def Store.record_compacted (st : StoreState) (s : Session) : IO (Result String Unit) := do {
    let meta_r <- Store.read_meta st.dir;
    match meta_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok m => do {
            let p : Path := history_path st.dir m.history_next;
            let ok <- write_verified p (Json.to_string (Session.messages_to_json s.history));
            if Bool.not ok then IO.pure (Result.err "could not write the compacted history")
            else do {
                let now <- Bench.now;
                let m1 : StoreMeta := Store.fill_title m s;
                let m2 : StoreMeta := { m1 with session := s, updated := now, history_next := m1.history_next + 1i64, history_base := m1.history_next };
                let wok <- write_meta_at st.dir m2;
                if wok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the session meta")
            }
        }
    }
}

/// A standalone user note committed to history (a plan approval's note):
/// one block at `history_next`, which advances in the same meta write.
pub def Store.append_history_note (st : StoreState) (s : Session) (text : String) : IO (Result String Unit) := do {
    let meta_r <- Store.read_meta st.dir;
    match meta_r {
        Result.err e => IO.pure (Result.err e),
        Result.ok m => do {
            let msg : Message := { role := Role.user, content := [Content.text text] };
            let p : Path := history_path st.dir m.history_next;
            let ok <- write_verified p (Json.to_string (Session.messages_to_json [msg]));
            if Bool.not ok then IO.pure (Result.err "could not write the history note")
            else do {
                let now <- Bench.now;
                let m1 : StoreMeta := Store.fill_title m s;
                let m2 : StoreMeta := { m1 with session := s, updated := now, history_next := m1.history_next + 1 };
                let wok <- write_meta_at st.dir m2;
                if wok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the session meta")
            }
        },
    }
}

pub def Store.record_output (st : StoreState) (s : Session) (lines : List TLine) (tstart : I64) : IO (Result String Unit) := do {
    let ar <- Store.append_transcript st.dir tstart lines;
    match ar {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => Store.update_meta st.dir s,
    }
}

#[partial]
def list_msg_len (ms : List Message) : I64 :=
    match ms {
        List.empty => 0,
        List.cons _ rest => 1 + list_msg_len rest,
    }

// ── IO: latest session ────────────────────────────────────────────────

#[partial]
def latest_go (here : Option SessionPlace) (names : List Path) (best : Option String) (best_t : I64) (best_c : I64) : IO (Option String) :=
    match names {
        List.empty => IO.pure best,
        List.cons dir rest => do {
            let isd <- IO.is_dir dir;
            if Bool.not isd then latest_go here rest best best_t best_c
            else do {
                let meta_r <- Store.read_meta dir;
                match meta_r {
                    Result.err _ => latest_go here rest best best_t best_c,
                    Result.ok m =>
                        if Bool.and (Store.in_place here m.place)
                            (Bool.or (m.updated > best_t) (Bool.and (m.updated == best_t) (m.created > best_c)))
                        then latest_go here rest (Option.some (Path.file_name dir)) m.updated m.created
                        else latest_go here rest best best_t best_c,
                }
            }
        },
    }

/// A session recorded at `there` belongs to `here`: the same repo. With no
/// known `here` (`PWD` unset) every session does.
pub def Store.in_place (here : Option SessionPlace) (there : Option SessionPlace) : Bool :=
    match here {
        Option.none => true,
        Option.some h => Place.same_repo h there,
    }

/// The sessions of `infos` that belong to `here`, order kept.
pub def Store.sessions_in (here : Option SessionPlace) (infos : List SessionInfo) : List SessionInfo :=
    List.filter (fn (i : SessionInfo) => Store.in_place here i.place) infos

/// The session of `here`'s repo with the greatest `meta.updated`
/// (`--continue`); `created` breaks a same-millisecond tie
/// (deterministically, without depending on the directory-name order).
pub def Store.latest_session (root : Path) (here : Option SessionPlace) : IO (Option String) := do {
    let names <- IO.list_dir root;
    latest_go here names Option.none 0 0
}

// ── IO: the session list (`/resume` picker) ───────────────────────────

def info_of (dir : Path) (m : StoreMeta) : SessionInfo :=
    let id : String := Store.base_name dir in
    let name : String := match m.name {
        Option.none => id,
        Option.some n => n,
    } in
    let description : String := match m.description {
        Option.none => "",
        Option.some d => d,
    } in
    // Annotated locals first: a deep field chain written straight into a
    // literal/argument position has produced garbage in compiled code.
    let turns : I64 := m.session.turns in
    let model : String := m.session.config.model in
    let created : I64 := m.created in
    let updated : I64 := m.updated in
    let place : Option SessionPlace := m.place in
    let info : SessionInfo := { id := id, name := name, description := description,
        turns := turns, model := model,
        created := created, updated := updated, place := place } in
    info

/// `a` sorts before `b`: newest `updated` first, `created` breaking ties.
def info_before (a : SessionInfo) (b : SessionInfo) : Bool :=
    let au : I64 := a.updated in
    let bu : I64 := b.updated in
    let ac : I64 := a.created in
    let bc : I64 := b.created in
    if I64.gt au bu then true
    else if I64.lt au bu then false
    else I64.gt ac bc

#[partial]
def insert_info (x : SessionInfo) (sorted : List SessionInfo) : List SessionInfo :=
    match sorted {
        List.empty => List.cons x List.empty,
        List.cons h rest =>
            if info_before h x then List.cons h (insert_info x rest)
            else List.cons x sorted,
    }

#[partial]
def sort_infos (xs : List SessionInfo) (acc : List SessionInfo) : List SessionInfo :=
    match xs {
        List.empty => acc,
        List.cons x rest => sort_infos rest (insert_info x acc),
    }

#[partial]
def collect_infos (names : List Path) (acc : List SessionInfo) : IO (List SessionInfo) :=
    match names {
        List.empty => IO.pure acc,
        List.cons dir rest => do {
            let isd <- IO.is_dir dir;
            if Bool.not isd then collect_infos rest acc
            else do {
                let meta_r <- Store.read_meta dir;
                match meta_r {
                    Result.err _ => collect_infos rest acc,
                    Result.ok m => collect_infos rest (List.cons (info_of dir m) acc),
                }
            }
        },
    }

/// Every saved session under the root, newest first. Meta-only (no
/// history is read), and anything that is not a decodable session
/// directory is skipped -- which also skips `debug/` and `procs/`.
pub def Store.list_sessions (root : Path) : IO (List SessionInfo) := do {
    let names <- IO.list_dir root;
    let infos <- collect_infos names List.empty;
    IO.pure (sort_infos infos List.empty)
}

/// Set or clear one title field (read-modify-write; the write is
/// atomic). `Option.none` clears it, so the next turn re-derives. A
/// rename deliberately leaves `updated` alone: it must not reorder the
/// picker.
pub def Store.write_title (dir : Path) (field : TitleField) (value : Option String) : IO (Result String Unit) := do {
    let r <- Store.read_meta dir;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok m => do {
            let m2 : StoreMeta := match field {
                TitleField.title_name => { m with name := value },
                TitleField.title_description => { m with description := value },
            };
            let ok <- write_meta_at dir m2;
            if ok then IO.pure (Result.ok unit) else IO.pure (Result.err "could not write the session meta")
        }
    }
}

/// Decode a block straight from its file text (used by page reads).
pub def Store.decode_block_of_text (text : String) : Result String (Pair StoreIndexBlock (List TLine)) :=
    match Json.parse text {
        Result.err _ => Result.err "transcript block is not valid JSON",
        Result.ok j => Store.decode_block j,
    }
