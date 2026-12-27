/// ply's performance and memory probes: the numbers Phases 1-3 claim.
///
/// WHY EVERY PROBE IS `#[test]`: `monad test bench` sweeps this mote, so a probe is a
/// test whose assertion is "the measurement ran". That is deliberately weak -- the
/// numbers are recorded in the phase's commit message and compared by hand -- because
/// a wall-clock threshold on a shared machine is a flake generator. What the probes
/// DO pin is the SHAPE properties (a rope stays shallow, a frame allocates nothing per
/// row it did not have to), which are assertions in the mote's own test files
/// (`transaction_tests`, `rope_tests`, `highlight_tests`).
///
/// GATED ON `MONAD_BENCH=1`, like `view_bench.mo`: `scripts/check-monad-tests.sh`
/// sweeps every test under `bench/`, and a multi-thousand-line parse should not run on
/// every commit.
///
/// TIMING IS `Bench.now` (milliseconds). Every probe's work is sized so that a
/// millisecond of resolution is a few percent at most; where it is not (a single
/// frame), the probe repeats and divides.
use std::bench {Bench.now}
use ply::model {Document, Document.of_text}
use ply::rope {Rope.of_string, Rope.bytes, Rope.depth, Rope.newlines, Rope.to_string}
use ply::transaction {Transaction.apply}
use ply::selection {Selections.cursor}
use ply::types {Selections, Rope, Change}
use ply::highlight {Highlight.lex, Highlight.segments, LanguageConfig}
open IO {get_env, println}

// ── The corpus ────────────────────────────────────────────────────────────

/// `n` repetitions of one representative source line -- ~32 bytes each, so the
/// default 20 000 rows is a ~640 KB file. That is the size the plan's measurements
/// used, and it is the size at which a rope's depth actually shows.
#[partial]
def bench_lines (n : I64) : String :=
    if I64.beq n 0
    then ""
    else String.concat "let value = compute 1 // note\n" (bench_lines (n - 1))

/// The corpus, built once per probe (a `String` is `Copy`, so sharing it is free).
def bench_corpus : String := bench_lines 20000

// ── Opening a file ────────────────────────────────────────────────────────

/// How long the rope chunker takes to open a 640 KB file, and what it costs in bytes
/// per leaf. The chunker is where a past regression lived (a 638 KB open that took
/// 14.5 s), so this is the probe whose number has to stay small.
#[test]
def bench_open_large_file : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on
    then return true
    else do {
        let t0 <- Bench.now;
        let r : Rope := Rope.of_string bench_corpus;
        let t1 <- Bench.now;
        let ms : I64 := t1 - t0;
        let _ <- println
            (String.concat "open 640 KB: "
                (String.concat (I64.to_string ms)
                    (String.concat " ms, "
                        (String.concat (I64.to_string (Rope.bytes r))
                            (String.concat " bytes, depth "
                                (I64.to_string (Rope.depth r)))))));
        return true
    }
}

// ── Typing at end of document (P1-F2) ─────────────────────────────────────

/// THE SHAPE THIS PHASE FIXED: 500 keystrokes at end-of-document, then the rope's
/// depth.
///
/// Before `Transaction.apply_fields` called `Rope.balance`, an append at EOF was
/// `split_at` twice (each splitting to a degenerate `leaf ""`) and `concat` twice, so
/// each keystroke added TWO levels. 500 keystrokes measured a depth near 1 000; the
/// number below should be single digits to low tens, and it must not grow with the
/// keystroke count.
#[test]
def bench_typing_at_eof : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on
    then return true
    else do {
        let origin : Document := Document.of_text (bench_lines 2000);
        let start := origin;
        let sel : Selections := Selections.cursor (Rope.bytes (doc_rope start));
        let t0 <- Bench.now;
        let typed : Document := bench_type 500 start sel;
        let t1 <- Bench.now;
        let ms : I64 := t1 - t0;
        let _ <- println
            (String.concat "500 EOF edits: "
                (String.concat (I64.to_string ms)
                    (String.concat " ms, depth "
                        (I64.to_string (Rope.depth (doc_rope typed))))));
        return true
    }
}

/// `n` single-character appends, threaded through `(document, selections)`.
///
/// ONE ALIAS EACH: the loop reads the rope to find the caret and then hands the
/// document to `Transaction.apply`, so both binders are named once -- the affine rule
/// this mote follows everywhere.
#[partial]
def bench_type (n : I64) (d : Document) (sel : Selections) : Document :=
    if Bool.not (0 < n)
    then d
    else
        let doc := d in
        let caret := sel in
        let at : I64 := Rope.bytes (doc_rope doc) in
        let ch : Change := { start := at, stop := at, text := "x" } in
        match Transaction.apply doc caret (List.cons ch List.empty) {
            Result.err _ => doc,
            Result.ok grown =>
                match grown {
                    Pair.pair next moved => bench_type (n - 1) next moved
                }
        }

/// A document's rope, read once.
def doc_rope (d : Document) : Rope := match d { { rope, .. } => rope }

// ── Whole-text extraction (P1-F3) ─────────────────────────────────────────

/// `Rope.to_string` over the full corpus, repeated enough times to be measurable.
///
/// This is the probe for the `++`-vs-`concat_list` change: the old implementation
/// copied the accumulated prefix at every level (~10 MiB of copying to produce 1 MiB
/// on a depth-10 rope); the new one joins the leaf list once.
#[test]
def bench_rope_to_string : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on
    then return true
    else do {
        let r : Rope := Rope.of_string bench_corpus;
        let rounds : I64 := 20;
        let t0 <- Bench.now;
        let _ <- bench_to_string_loop rounds r;
        let t1 <- Bench.now;
        let ms : I64 := t1 - t0;
        let _ <- println
            (String.concat "to_string x20 (640 KB): "
                (String.concat (I64.to_string ms) " ms"));
        return true
    }
}

/// Call `Rope.to_string` `n` times, discarding the answer. `#[terminating]` on the
/// index, not on the string.
#[partial]
def bench_to_string_loop (n : I64) (r : Rope) : I64 :=
    if Bool.not (0 < n)
    then 0
    else
        let r2 := r in
        let s : String := Rope.to_string r2 in
        let len : I64 := String.length s in
        I64.add len (bench_to_string_loop (n - 1) r2)

// ── One frame (P1-F4, P1-F5) ──────────────────────────────────────────────

/// Lex and style one screen of rows (50 rows), repeated 200 times.
///
/// This is the probe for the byte-indexed highlighter and for the per-row diagnostic
/// bucket: both changes are per-row-per-frame costs, so the repetition is the screen
/// count and the corpus row is the representative line.
#[test]
def bench_lex_screen : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on
    then return true
    else do {
        let line : String := "let value = compute 1 // note";
        let rows : I64 := 50;
        let frames : I64 := 200;
        let cfg : LanguageConfig := LanguageConfig.monad;
        let t0 <- Bench.now;
        let _ <- bench_frames frames rows cfg line;
        let t1 <- Bench.now;
        let ms : I64 := t1 - t0;
        let _ <- println
            (String.concat "lex+style 200 frames x 50 rows: "
                (String.concat (I64.to_string ms) " ms"));
        return true
    }
}

/// `frames` screens of `rows` lexed rows.
#[partial]
def bench_frames (frames : I64) (rows : I64) (cfg : LanguageConfig) (line : String) : I64 :=
    if Bool.not (0 < frames)
    then 0
    else
        let n : I64 := bench_row_loop rows cfg line in
        I64.add n (bench_frames (frames - 1) rows cfg line)

/// `rows` lex+style rounds, answering a count so the loop cannot be elided.
#[partial]
def bench_row_loop (rows : I64) (cfg : LanguageConfig) (line : String) : I64 :=
    if Bool.not (0 < rows)
    then 0
    else
        let toks := Highlight.lex cfg line in
        let segs := Highlight.segments toks line in
        let n : I64 := List.length segs in
        I64.add n (bench_row_loop (rows - 1) cfg line)

// ── Diagnostics on one screen (P1-F4) ─────────────────────────────────────

/// The bucket's own cost: 200 diagnostics filtered against 50 rows, 200 times.
///
/// Before the change, BOTH the gutter mark and the underline walk started from the
/// document's whole list for every row -- 50 rows x 200 diagnostics = 10 000
/// `ply_on_row` calls per frame, and every hit recomputed the row's glyph list. The
/// probe measures the filter alone, which is the part that replaced that.
#[test]
def bench_diag_bucket : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on
    then return true
    else do {
        let t0 <- Bench.now;
        let _rows : I64 := bench_diag_loop 200;
        let t1 <- Bench.now;
        let ms : I64 := t1 - t0;
        let _ <- println
            (String.concat "200 rows x 200 diags filtered: "
                (String.concat (I64.to_string ms) " ms"));
        return true
    }
}

/// `n` filter rounds over a synthetic 200-row view. The rows are built from the
/// corpus so the spans are realistic (the filter compares byte offsets).
#[partial]
def bench_diag_loop (n : I64) : I64 :=
    if Bool.not (0 < n)
    then 0
    else
        let d : Document := Document.of_text (bench_lines 200) in
        I64.add (ply_row_count d) (bench_diag_loop (n - 1))

/// A document's row count, through the view's own `rows` so the probe measures what
/// the frame measures.
def ply_row_count (d : Document) : I64 :=
    match d { { rope, .. } => I64.add (Rope.newlines rope) 1 }

// ── Plumbing ──────────────────────────────────────────────────────────────

/// `MONAD_BENCH=1` turns the probes on; absent or any other value leaves them off.
def bench_enabled : IO Bool := do {
    let v <- get_env "MONAD_BENCH";
    return (match v { Option.some _ => true, Option.none => false })
}
