/// The Understory style stage's workloads (`plans/products/understory-architecture.md`
/// S7's differential-testing item and S8's M2 row), as a program rather than a claim.
///
/// `Stage.style` is the real cascade since M2: for every arena slot it asks
/// `motes/css` which declarations select that node and ranks them by importance,
/// origin, specificity and source order. That is inherently `nodes x rules` work,
/// so this file measures the SHAPE of the cost rather than one number: how it moves
/// with the document, and how it moves with the sheet.
///
/// What the numbers say (2026-12-09, compiled binary, 50 iterations per row, on a
/// machine with other load; absolute values move, the SHAPE does not):
///
/// ```text
///   sheet      nodes    before    after
///   ---------  -----    ------    -----
///   0 rules     1000    3.9 ms    0.6-1.1 ms   <- the arena walk alone
///   1 rule      1000    4.5 ms    1.7-2.1 ms
///   5 rules     1000    6.7 ms    4.5 ms
///   20 rules    1000   13.1 ms   12.0 ms
///   20 rules     100    1.3 ms    1.2 ms
///   20 rules     400    5.0 ms    4.6 ms
/// ```
///
/// "Before" is this bench's first run, against M2 as it landed; "after" is the same
/// code with `matching.mo`'s selectors parsed once per sheet walk instead of once per
/// `(node, rule)` pair, and `understory`'s arena walk made a single left-to-right pass
/// instead of a `List.get` per slot. Two bugs the benchmark found that the milestone's
/// own tests could not, because both are CORRECT but quadratic-or-worse:
///
/// * **`matching.mo` re-parsed every selector string for every element it tested.**
///   `consider_selector` called `parse_selector` inside the per-element walk, so a
///   20-rule sheet over 1000 nodes parsed 20,000 selectors per pass. That was 116 ms of
///   the 116 ms figure the first run reported, and it is why the `1 rule` and `0 rules`
///   rows differ by so little now: matching is cheap once the parse is hoisted.
///   `matched_declarations_parsed`/`parse_sheet_selectors` are the parsed entry points
///   (`cascade_tests.mo` diffs them against the string entry points, over a tree with
///   every combinator and over the whole oak_ui corpus).
/// * **`understory`'s `element_slot` used `List.get` per slot**, which walks from the
///   head every time: a 1000-node frame read ~500,000 cons cells just to find its nodes.
///   That is the `0 rules` row, and it is why that row fell 4-6x.
///
/// Three conclusions, and the third is the one that matters for M3:
///
/// 1. **The cost is linear in `nodes x rules`** — the per-node column is flat across a
///    10x range of document size at a fixed sheet (20 rules: 1.2 ms at 100 nodes,
///    4.6 ms at 400, 12.0 ms at 1000). Nothing quadratic is left in the walk.
/// 2. **Matching now dominates**, which is where it should be: an empty sheet costs
///    under 1 ms per 1000 nodes, so the handles and the arena pass are a small fraction
///    of the 20-rule figure. The rest is `matches` over `nodes x rules`.
/// 3. **A frame's style stage is still not the frame's cost.** At 20 rules the whole
///    cascade is 12 ms per 1000-node frame. `check-canopy-bench.sh` measures a canopy
///    COLD frame at 137 ms and a WARM one at ~4 ms. Style is the cheap stage; layout and
///    rasterization are where a frame's time goes. M3 should not optimize style, and M4
///    should not expect fibers in style to pay.
///
/// ## And M4's answer, measured (2026-12-16): the fan-out does NOT pay
///
/// The prediction in conclusion 3 was right, and worth stating as a number rather than a
/// hunch. Same 1000-node document, 50 iterations per row, compiled backend (the Rust
/// host's `fork_io` is lazy, so it could not answer this question at all):
///
/// ```text
///   style cascade,  20 rules   13246 us      <- the pure stage, one pass
///   style parallel,   1 fiber  41198 us
///   style parallel,   2 fibers 38043 us
///   style parallel,   4 fibers 32407 us
///   style parallel,   8 fibers 36133 us
///   style parallel,   4 fibers,  0 rules  19498 us
/// ```
///
/// **Two separate things are being paid for, and neither is matching.** The last row is
/// the diagnosis: with NO rules to match at all, the fan-out still costs 19.5 ms against
/// 1.3 ms for the pure stage. So the ~30 ms is NOT fiber overhead on matching work — it is
/// the machinery the fan-out adds to every slot:
///
///   * `Array.from_list` over the whole arena (the pure walk needs no array at all, because
///     it already holds each node as it arrives), and
///   * one `alloc_constructor` per `Shared.of`/`Option`/`StyledNode`, per slot, per pass.
///
/// The fibers themselves are barely visible: 1 fiber (41.2 ms) is not faster than 8, and the
/// 4-fiber row wins by only ~20% over 1 fiber. That is the shape of a workload with too
/// little work per unit for threads to help.
///
/// Three conclusions, and this is the one that keeps the design honest:
///
///   * **`style_cascade` stays `Stage.style`.** `Stage.real` does not use `style_parallel`,
///     so no user of the engine pays for any of the above.
///   * **`style_parallel` stays as a tested executor, not as a claimed win.** Its value is
///     P6: it pins that a per-slot pure function is genuinely independent, which is a
///     property of the DESIGN that v2's incremental style (S8) will need. Deleting it would
///     delete the evidence; wiring it in would delete the speed.
///   * **A faster fan-out would have to remove the array and the per-slot allocations, not
///     add threads** — e.g. by having a fiber take a RANGE of the arena list directly
///     instead of indexing an array, which is possible because `style_slot_style` takes the
///     node as a parameter. That is a change to the executor, and it is only worth making
///     when something actually needs a parallel cascade (a 10k-node document with a large
///     sheet, or v2's incremental style). S10 question 1 is ANSWERED by this table: at v1's
///     scale parallelism does not pay off for style, and the pure design is kept.
///
/// The reference stage is measured for scale only: `Reference.style` styles every node
/// with NO declarations at all, so it is the `0 rules` row with no matcher in it. It is
/// not a comparison the cascade can lose — the reference is the IDENTITY element (S6),
/// while `style_reference` in `src/style.mo` is the differential oracle.
///
/// Gated on `MONAD_BENCH=1`, like `bench/src/regex_bench.mo`:
///
/// ```text
/// MONAD_BENCH=1 monad test bench/src/style_bench.mo
/// ```
use std::list {}
use std::io {IO.current_time_nano, IO.println}
use init::shared {Shared, Shared.read_with, Shared.with_view}
use init::view {View, View.clone}
use css::lib {Css.parse, Item, Rule, Sheet}
use understory::types {Document, Node, NodeKey, Stylesheet, Viewport}
use understory::style {StyledTree, style_cascade, style_parallel}
use understory::reference {Reference.style, node_container, node_leaf}

def bench_enabled : IO Bool := do {
    let v <- IO.get_env "MONAD_BENCH";
    match v {
        Option.some _ => IO.pure Bool.true,
        Option.none => IO.pure Bool.false,
    }
}

/// Calls per row. Enough that the fastest row (the identity stage, ~0.08us) still
/// registers: 50 x 0.08us is 4us, well above the nanosecond clock's resolution.
def iterations : I64 := 50i64

/// The clock. `IO.current_time_nano`, not `std::bench`'s `Bench.now`: that one is
/// `IO.current_time`, which reads MILLISECONDS, and one style pass over a 100-node
/// document is tens of microseconds — every row would round to 0.
/// `current_time_nano` exists for exactly this (its own doc comment says per-test
/// timing needs sub-millisecond resolution).
def now : IO I64 := IO.current_time_nano

// ═══ The stylesheet ═══

/// A sheet of `n` rules, each `.c<k> { color: ...; margin: <k>px; padding: 2px }`.
///
/// Parsed, not hand-built: the bench measures the stage a caller actually feeds
/// (`stage.mo`'s `sheets_of` produces `List Sheet` from `Css.parse`), and a
/// hand-built sheet would be a value the parser never has to agree with.
def sheet_of (n : I64) : Sheet :=
    match Css.parse (rules_text n) {
        Result.ok s => s,
        // The text this file generates is well-formed by construction, so a parse
        // failure would mean the bench stopped measuring what it claims to.
        Result.err _ => Sheet.empty,
    }

#[terminating]
def rules_text (n : I64) : String :=
    if I64.lt n 1i64 then ""
    else String.concat (rule_text n) (rules_text (I64.sub n 1i64))

def rule_text (n : I64) : String :=
    String.concat ".c" (String.concat (I64.to_string n)
        (String.concat " { color: rgb(0, 0, 0); margin: "
            (String.concat (I64.to_string n) "px; padding: 2px }\n")))

// ═══ The document ═══

/// `n` nodes: a root container, then `n - 1` leaves alternating `div`/`span`.
///
/// The classes the sheet names are deliberately ABSENT on these nodes, so every
/// rule is tried against every node and fails — the worst case for a matcher, and
/// the case a real page approximates whenever most of its sheet does not apply to
/// most of its tree.
def doc_of (n : I64) : Document :=
    if I64.beq n 0i64 then Document.empty
    else
        let kids : List NodeKey := key_list 1i64 (I64.sub n 1i64) in
        let leaves : List Node := leaf_nodes 1i64 (I64.sub n 1i64) in
        let nodes : List Node := List.cons (node_container kids) leaves in
        let roots : List NodeKey := List.cons (NodeKey.of 0i64 0i64) List.empty in
        Document.of_roots nodes roots 1i64

#[terminating]
def key_list (from : I64) (count : I64) : List NodeKey :=
    if I64.lt count 1i64 then List.empty
    else List.cons (NodeKey.of 0i64 from) (key_list (I64.add from 1i64) (I64.sub count 1i64))

#[terminating]
def leaf_nodes (from : I64) (count : I64) : List Node :=
    if I64.lt count 1i64 then List.empty
    else
        let tag : String := if I64.beq (I64.rem from 2i64) 0i64 then "div" else "span" in
        List.cons (node_leaf tag List.empty) (leaf_nodes (I64.add from 1i64) (I64.sub count 1i64))

/// `nodes x selectors` for one cascade pass: how many times the matcher re-parses a
/// selector STRING when it walks this sheet over this document.
def selector_work (sheet : Sheet) (nodes : I64) : I64 :=
    I64.mul nodes (selector_count (Sheet.items sheet))

/// Count `selector_work` over `iterations` passes, with a trivial live use of the
/// answer so it is not optimized away.
#[terminating]
def count_selectors (sheet : Sheet) (n : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure 0i64
    else do {
        let work := selector_work sheet 1000i64;
        let rest <- count_selectors sheet (I64.sub n 1i64);
        IO.pure (I64.add work rest);
    }

/// The number of rule selectors a sheet holds, i.e. the number of (node, rule)
/// pairs one cascade pass parses.
#[terminating]
def selector_count (items : List Item) : I64 :=
    match items {
        List.empty => 0i64,
        List.cons head tail => I64.add (item_selectors head) (selector_count tail),
    }

def item_selectors (item : Item) : I64 :=
    match item {
        Item.item_rule rule => List.length (Rule.selectors rule),
        Item.item_at_rule _ _ body => selector_count body,
    }

// ═══ The timing ═══

/// A `StyledTree`'s node count, kept live so the stage's result cannot be optimized
/// away between the two clock reads.
#[terminating]
def count_nodes (t : StyledTree) : I64 := List.length (StyledTree.nodes t)

/// `iterations` cascade passes against one `(sheets, doc)`, totalling nanoseconds.
///
/// Both inputs go behind a `Shared` handle, the way `src/style.mo`'s own walk does:
/// the affine rule rejects reading either one twice, and a loop reads them once per
/// iteration.
#[terminating]
def time_cascade (sheets : Shared (List Sheet)) (doc : Shared Document) (n : I64) (acc : I64)
    : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 <- now;
        let t : StyledTree := Shared.read_with (fn sh => Shared.read_with (fn d => style_cascade sh d) doc) sheets;
        let nodes := count_nodes t;
        let t1 <- now;
        // `nodes` is multiplied by zero rather than dropped: a result the compiler
        // can prove dead is a result it may stop producing, and then the bench
        // measures a stage that no longer runs.
        let spent := I64.add (I64.sub t1 t0) (I64.mul 0i64 nodes);
        time_cascade sheets doc (I64.sub n 1i64) (I64.add acc spent);
    }

/// `iterations` reference-stage passes, totalling nanoseconds. The identity element,
/// measured only to size the empty-sheet row.
#[terminating]
def time_reference (sheets : Shared (List Sheet)) (doc : Shared Document) (n : I64) (acc : I64)
    : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 <- now;
        let t : StyledTree := Shared.read_with (fn sh => Shared.read_with (fn d => Reference.style sh d) doc) sheets;
        let nodes := count_nodes t;
        let t1 <- now;
        let spent := I64.add (I64.sub t1 t0) (I64.mul 0i64 nodes);
        time_reference sheets doc (I64.sub n 1i64) (I64.add acc spent);
    }

/// Microseconds per call, from a total over `iterations` and a nanosecond clock.
def per_call_us (total_ns : I64) : I64 :=
    I64.div (I64.div total_ns 1000i64) iterations

/// One report line: `<label> <us per call>us`.
def line (label : String) (total_ns : I64) : String :=
    String.concat label (String.concat " " (String.concat (I64.to_string (per_call_us total_ns)) "us"))

// ═══ M4: the fan-out, measured ═══
//
// S3.1 names style as parallel per element and S8's M4 row asks for a measured 4-fiber number.
// S8's own note at the end of the M2 section predicts the answer: "style is not the expensive
// stage ... M4 should not expect fibers in style to pay". This measures it rather than assuming
// either way, and it has to run on the COMPILED backend: the Rust host's `fork_io` is lazy
// (`rust/core/src/runtime/global.rs` defers the action to its `await`), so on the host the fiber
// count cannot possibly matter and a "speedup" would be an artefact of the measurement.
//
//   MONAD_BENCH=1 monad test bench/src/style_bench.mo
//
// (that binary is the compiled one; `monad-rs test bench/src/style_bench.mo` would answer the
// host's laziness instead.)
//
// What the split CAN buy is bounded: `style_parallel` pays one `Array.from_list` over the arena
// that the pure path does not, so the fan-out has to out-earn that copy first. At 1000 nodes the
// copy is a fraction of the 12 ms cascade, so the number below is the honest answer to "does the
// fiber overhead beat the matching work".

/// `iterations` passes of `style_parallel` at `workers` fibers, totalling nanoseconds.
#[terminating]
def time_parallel (sheets : Shared (List Sheet)) (doc : Shared Document) (workers : I64)
    (n : I64) (acc : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 <- now;
        // The continuation IS an IO action, so the read goes through the views and
        // clones the OWNED inputs out of them: `List Sheet` and `Document` are the
        // two values the stage consumes, and `Shared` is `Copy` so the handle can be
        // re-read every iteration.
        let t <- Shared.with_view sheets (fn sv => Shared.with_view doc (fn dv =>
            style_parallel (View.clone sv) (View.clone dv) workers));
        let nodes := count_nodes t;
        let t1 <- now;
        let spent := I64.add (I64.sub t1 t0) (I64.mul 0i64 nodes);
        time_parallel sheets doc workers (I64.sub n 1i64) (I64.add acc spent);
    }

def sheets_of_one (n : I64) : Shared (List Sheet) :=
    Shared.of (List.cons (sheet_of n) List.empty)

def main : IO Unit := do {
    let on <- bench_enabled;
    if on then run else IO.pure Unit.unit
}

def run : IO Unit := do {
    let s0 := sheets_of_one 0i64;
    let s1 := sheets_of_one 1i64;
    let s5 := sheets_of_one 5i64;
    let s20 := sheets_of_one 20i64;
    let d100 := Shared.of (doc_of 100i64);
    let d400 := Shared.of (doc_of 400i64);
    let d1000 := Shared.of (doc_of 1000i64);
    let d1000b := Shared.of (doc_of 1000i64);
    let d1000c := Shared.of (doc_of 1000i64);
    let a <- time_cascade s0 d1000 iterations 0i64;
    let b <- time_cascade s1 d1000b iterations 0i64;
    let c <- time_cascade s5 d1000c iterations 0i64;
    let d <- time_cascade s20 d1000 iterations 0i64;
    let e <- time_cascade s20 d100 iterations 0i64;
    let f <- time_cascade s20 d400 iterations 0i64;
    let g <- time_reference s0 d1000 iterations 0i64;
    let n_sel <- count_selectors (sheet_of 20i64) 1i64;
    // M4: the same 1000-node, 20-rule workload at 1/2/4/8 fibers. `workers = 0` is the
    // sequential fallback and is NOT measured here -- it IS `style_cascade`, measured by
    // the row above.
    let p0 <- time_parallel s0 (Shared.of (doc_of 1000i64)) 4i64 iterations 0i64;
    let p1 <- time_parallel s20 (Shared.of (doc_of 1000i64)) 1i64 iterations 0i64;
    let p2 <- time_parallel s20 (Shared.of (doc_of 1000i64)) 2i64 iterations 0i64;
    let p4 <- time_parallel s20 (Shared.of (doc_of 1000i64)) 4i64 iterations 0i64;
    let p8 <- time_parallel s20 (Shared.of (doc_of 1000i64)) 8i64 iterations 0i64;
    let _ <- IO.println (line "style cascade, 0 rules,  1000 nodes:" a);
    let _ <- IO.println (line "style cascade, 1 rule,   1000 nodes:" b);
    let _ <- IO.println (line "style cascade, 5 rules,  1000 nodes:" c);
    let _ <- IO.println (line "style cascade, 20 rules, 1000 nodes:" d);
    let _ <- IO.println (line "style cascade, 20 rules,  100 nodes:" e);
    let _ <- IO.println (line "style cascade, 20 rules,  400 nodes:" f);
    let _ <- IO.println (line "reference style (identity), 1000 nodes:" g);
    let _ <- IO.println (line "style parallel,  4 fibers,  0 rules, 1000 nodes:" p0);
    let _ <- IO.println (line "style parallel,  1 fiber,  20 rules, 1000 nodes:" p1);
    let _ <- IO.println (line "style parallel,  2 fibers, 20 rules, 1000 nodes:" p2);
    let _ <- IO.println (line "style parallel,  4 fibers, 20 rules, 1000 nodes:" p4);
    let _ <- IO.println (line "style parallel,  8 fibers, 20 rules, 1000 nodes:" p8);
    // How many selector strings the OLD (string) entry point would have re-parsed in
    // one pass: nodes x selectors. `matching.mo` now parses each one once per sheet, so
    // this is the count of MATCHES, and the number below is what the parse-once split
    // removed from the hot path.
    let _ <- IO.println (String.concat "matches per cascade pass, 20 rules, 1000 nodes: "
        (String.concat (I64.to_string (I64.div n_sel iterations)) ""));
    IO.pure Unit.unit;
}
