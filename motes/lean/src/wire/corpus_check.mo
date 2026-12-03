/// The end-to-end wire check: decode EVERY line of a real arena export.
///
/// This is the Phase 0 gate. It is a separate program rather than a second
/// `[[bin]]`: it reads a file from the arena checkout, so it must not ship in
/// `monad-lean`.
///
/// Run it against the corpus:
///
///     cat tests/**/*.ndjson | monad run motes/lean/src/wire/corpus_check.mo
///
/// It reports how many lines decoded and how many did not, names the first five
/// failures, and exits 1 if any line failed. A single pass over all 28 files is
/// the evidence that the schema covers the format; the unit tests pin the
/// interesting shapes, this pins that there are no others.
///
/// ## Why it streams
///
/// `IO.read_line` per line, not `IO.read_file`: a real export is far past the
/// 64 KiB where the compiled backend's whole-file read breaks
/// (`implementations/compiled-read-file-second-chunk`). Streaming is also what
/// the real replay driver does, so this exercises the path that will ship.
///
/// ## Why each decision is its own `def`
///
/// A `match` may not be a STATEMENT inside a `do` block -- only the block's
/// final expression -- so `drain`/`step`/`line_step`/`apply_step` split the
/// stream loop around its decisions.
use std::stream {StreamError}
use std::list {}
use std::map {BTreeMap}
use json::json {Json, Json.Number, Json.object_get, Json.get_num_i64}
use std::io {IO.println, IO.write_stderr, IO.read_line}
use lib::wire::lex {parse_line, WireError}
use lib::wire::parse {
    Tables, Tables.empty, decode_name, decode_level, decode_expr, object_of
}
use lib::wire::decl {decode_decl_json}
use lib::kernel::env {ConstantInfo}

/// One decoded line's effect on the tables.
pub type LineKind {
    line_meta,
    line_name (idx : I64),
    line_level (idx : I64),
    line_expr (idx : I64),
    line_decl,
}

/// Classify a line by which index/kind key it carries. The `meta` header is
/// checked first because it has no index at all.
def kind_of (o : BTreeMap String Json) : LineKind :=
    match (Json.object_get "meta" o) {
        Option.some _ => line_meta,
        Option.none => kind_no_meta o,
    }

def kind_no_meta (o : BTreeMap String Json) : LineKind :=
    match (Json.object_get "in" o) {
        Option.some v => idx_kind v line_name,
        Option.none => kind_no_name o,
    }

def kind_no_name (o : BTreeMap String Json) : LineKind :=
    match (Json.object_get "il" o) {
        Option.some v => idx_kind v line_level,
        Option.none => kind_no_level o,
    }

def kind_no_level (o : BTreeMap String Json) : LineKind :=
    match (Json.object_get "ie" o) {
        Option.some v => idx_kind v line_expr,
        Option.none => line_decl,
    }

def idx_kind (v : Json) (mk : I64 -> LineKind) : LineKind :=
    mk (int_or_zero v)

def int_or_zero (v : Json) : I64 :=
    match (Json.get_num_i64 (Result.ok (num_of v))) {
        Result.ok n => n,
        Result.err _ => 0i64,
    }

def num_of (v : Json) : Json.Number :=
    match v {
        Json.num n => n,
        Json.null => Json.Number.int 0i64,
        Json.str _ => Json.Number.int 0i64,
        Json.bool _ => Json.Number.int 0i64,
        Json.array _ => Json.Number.int 0i64,
        Json.object _ => Json.Number.int 0i64,
    }

// ─── Applying one line ───────────────────────────────────────────────

def apply_line (line : String) (t : Tables) : Result WireError Tables :=
    match (parse_line line) {
        Result.err e => Result.err e,
        Result.ok j => apply_json j t,
    }

def apply_json (j : Json) (t : Tables) : Result WireError Tables :=
    match (object_of "line" j) {
        Result.err e => Result.err e,
        Result.ok o => apply_kind (kind_of o) o t,
    }

def apply_kind (k : LineKind) (o : BTreeMap String Json) (t : Tables) : Result WireError Tables :=
    match k {
        line_meta => Result.ok t,
        line_name idx => decode_name o t idx,
        line_level idx => decode_level o t idx,
        line_expr idx => decode_expr o t idx,
        line_decl => decl_tables (decode_decl_json o t) t,
    }

/// A declaration carries no interning index, so the tables are unchanged.
/// `inductive` yields several declarations at once; that is still one line.
def decl_tables (r : Result WireError (List ConstantInfo)) (t : Tables) : Result WireError Tables :=
    match r {
        Result.ok _ => Result.ok t,
        Result.err e => Result.err e,
    }

// ─── The stream loop ─────────────────────────────────────────────────

#[terminating]
def drain (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) := do {
    let r <- IO.read_line;
    step r t ok bad
}

#[terminating]
def step (r : Result StreamError (Option String)) (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) :=
    match r {
        Result.err _ => report_read_error t ok bad,
        Result.ok inner => step_inner inner t ok bad,
    }

/// Two `match`es, not one: a constructor pattern NESTED inside another
/// (`Result.ok (Option.some line)`) is a parse error in Monad, reported at the
/// enclosing `match`.
#[terminating]
def step_inner (inner : Option String) (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) :=
    match inner {
        Option.none => IO.pure (Pair.pair ok bad),
        Option.some line => line_step line t ok bad,
    }

#[terminating]
def report_read_error (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) := do {
    IO.write_stderr "corpus_check: stdin read failed\n";
    IO.pure (Pair.pair ok bad)
}

#[terminating]
def line_step (line : String) (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) :=
    if String.is_empty (String.trim line)
    then drain t ok bad
    else apply_step (apply_line line t) t ok bad

#[terminating]
def apply_step (m : Result WireError Tables) (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) :=
    match m {
        Result.ok t2 => drain t2 (I64.add ok 1i64) bad,
        Result.err e => report_bad_line e t ok bad,
    }

/// Name the first five failures on stderr. A schema bug repeats on every line,
/// so five diagnoses it and a full dump would bury the count.
#[terminating]
def report_bad_line (e : WireError) (t : Tables) (ok : I64) (bad : I64) : IO (Pair I64 I64) := do {
    let n : I64 := I64.add (I64.add ok bad) 1i64;
    if I64.lt n 6i64
    then IO.write_stderr (String.concat "corpus_check: line "
        (String.concat (I64.to_string n)
            (String.concat ": " (String.concat (WireError.to_string e) "\n"))))
    else IO.write_stderr "";
    drain t ok (I64.add bad 1i64)
}

/// `main : IO I64`, so the exit code is the returned value -- the same contract
/// `main.mo` uses, and the same one the arena reads.
def main : IO I64 := do {
    let counts <- drain Tables.empty 0i64 0i64;
    finish counts
}

def finish (counts : Pair I64 I64) : IO I64 :=
    match counts {
        Pair.pair ok bad => do {
            IO.println (String.concat "corpus_check: "
                (String.concat (I64.to_string ok)
                    (String.concat " decoded, "
                        (String.concat (I64.to_string bad) " failed"))));
            IO.pure (if I64.gt bad 0i64 then 1i64 else 0i64)
        },
    }
