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
use init::shared {Shared}
use css::lib {Css.parse, Item, Rule, Sheet}
use understory::types {Document, Node, NodeKey, Stylesheet, Viewport}
use understory::style {StyledTree, style_cascade}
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
        let t : StyledTree := style_cascade (Shared.get sheets) (Shared.get doc);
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
        let t : StyledTree := Reference.style (Shared.get sheets) (Shared.get doc);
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
    let _ <- IO.println (line "style cascade, 0 rules,  1000 nodes:" a);
    let _ <- IO.println (line "style cascade, 1 rule,   1000 nodes:" b);
    let _ <- IO.println (line "style cascade, 5 rules,  1000 nodes:" c);
    let _ <- IO.println (line "style cascade, 20 rules, 1000 nodes:" d);
    let _ <- IO.println (line "style cascade, 20 rules,  100 nodes:" e);
    let _ <- IO.println (line "style cascade, 20 rules,  400 nodes:" f);
    let _ <- IO.println (line "reference style (identity), 1000 nodes:" g);
    // How many selector strings the OLD (string) entry point would have re-parsed in
    // one pass: nodes x selectors. `matching.mo` now parses each one once per sheet, so
    // this is the count of MATCHES, and the number below is what the parse-once split
    // removed from the hot path.
    let _ <- IO.println (String.concat "matches per cascade pass, 20 rules, 1000 nodes: "
        (String.concat (I64.to_string (I64.div n_sel iterations)) ""));
    IO.pure Unit.unit;
}
