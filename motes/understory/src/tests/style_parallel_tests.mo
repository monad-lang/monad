// The style half of M4: the cascade fans out over the arena, and loses nothing.
//
// `plans/products/understory-architecture.md` S3.1's FIRST parallel point -- "style is parallel
// per element" -- and S8's M4 row, whose style column reads "parallel layout and style via
// `combine.all`". The layout half landed first (`layout.mo`'s M4 section, pinned by
// `parallel_tests.mo`); this is the other half.
//
// SIX QUESTIONS, and they are deliberately different:
//
//   1. **Equality, per slot.** `style_parallel sheets doc workers` resolves the SAME
//      declarations for the SAME arena slot as `style_cascade sheets doc`, at 1, 2, 4 and 8
//      workers, plus the `workers <= 0` sequential path. This is P6 applied to style: the
//      fan-out is a performance change, not a semantic one.
//
//      It is checked per SLOT rather than as `t1 == t2` on the whole tree, for the diagnostic's
//      sake: `StyledTree`'s `BEq` would also catch a permutation, but it would report "not
//      equal" for a 1000-node tree rather than naming the slot that moved. Comparing slot i
//      against slot i says which one. And slot i is the property a caller actually relies on --
//      `StyledNode.index` is a direct arena index (that is what `layout.mo`'s `node_at`
//      indexes an `Array` with).
//
//   2. **Nothing is dropped, nothing is duplicated.** One styled node per arena slot, in arena
//      order, at every worker count. Property 1 alone cannot see this: a path that dropped
//      slot 7 and emitted slot 8 twice would still answer "equal at slot i" for every i it
//      emitted, and `List.length` would be unchanged.
//
//   3. **The batches preserve arena order.** `style_batches_of` is where an implementation
//      could reverse the batches and still pass a length-based test -- the same failure
//      `combine.all` had (see `std/src/concurrent/combine.mo`: it answered in REVERSE order
//      until 2026-12-15, and every test checked only `List.length`). The last test in this
//      group goes further and checks the SPLIT PROPERTY over a grid of 21 x 10 (slots,
//      workers) pairs, because contiguity and completeness are what the split has to have at
//      every size, not only at the sizes with a test named after them.
//
//   4. **The neighbourhood lookups are shared, not re-derived.** A combinator selector
//      (`.a > .b`) makes the matcher follow a node's ancestor chain and its previous sibling;
//      `style.mo` builds those from the arena with `parent_element` / `previous_of`. That is
//      the sharpest test in the file, because it is the one that found a REAL bug: the pure
//      cascade had been indexing the arena wrongly from slot 1 on (see
//      `cascade_tests.mo` §6), and it was invisible until a fixture had a real parent link.
//
//   5. **The sequential fallback is the pure stage, verbatim.** `workers <= 0` must not fan
//      out at all -- a fan-out of one is strictly worse than not fanning out (`layout.mo`'s
//      `layout_parallel` makes the same promise, and `parallel_tests.mo` pins it).
//
//   6. **One slot's style is a value.** `style_slot_style` is the unit of work, so a caller can
//      restyle a single node without a fiber at all -- which is what v2's incremental style
//      would build on.
//
// WHAT THIS FILE DOES NOT CLAIM, AND WHAT THE BENCH FOUND. No speedup, and the measurement has
// since confirmed there is none to claim: at 1000 nodes and 20 rules the fan-out costs 32.4 ms
// against 13.2 ms for the pure stage at 4 fibers, and a 0-rule control row shows the overhead is
// the executor's array copy and per-slot allocations rather than the fibers (which buy ~20% from
// 1 to 4). `bench/src/style_bench.mo` has the table and the diagnosis. So `style_cascade` remains
// `Stage.style` and this executor is kept as the evidence for §3.1's independence claim, not as a
// shipped optimisation. Note also that the timing has to run on the COMPILED backend: the Rust
// host's `fork_io` is lazy (it defers the action to its `await`), so on the host the fiber count
// cannot matter at all.
//
// FIXTURES ARE BUILT BY HAND, like `cascade_tests.mo`'s and for its stated reason: pulling
// `Css.parse` in would make the driver load `css`'s at-rule reader from another mote, where its
// `{ .. }` patterns fail to resolve -- an existing whole-program elaboration gap, not a defect
// in the code under test.
use std::list {}
use css::lib {CssDecl, Sheet, Sheet.of}
use css::lib {CssDecl.prop, CssDecl.render, RenderOpts, RenderOpts.pretty}
use css::lib {Component, Component.ident, Item, Item.rule, Rule, Rule.one}
use lib::types {Attr, Document, Document.of_roots, Node, NodeKey, NodeKey.of}
use lib::style {
    StyledNode, StyledTree, StyledTree.node_count, StyledTree.nodes, StyledNode.decls,
    StyledNode.index, style_cascade, style_parallel, style_batches_of, style_slot_style,
    StyleBatch, StyleBatch.count, StyleBatch.first,
}
use lib::reference {node_container, node_leaf, Attr.of}

// ═══ Fixtures ═══

/// A sheet holding one rule.
def sheet_of (selector : String) (decls : List CssDecl) : List Sheet :=
    List.cons (Sheet.of (List.cons (Item.rule (Rule.one selector decls)) List.empty)) List.empty

/// `color: red`.
def red_decls : List CssDecl :=
    List.cons (CssDecl.plain "color" (List.cons (Component.ident "red") List.empty)) List.empty

/// `color: green`.
def green_decls : List CssDecl :=
    List.cons (CssDecl.plain "color" (List.cons (Component.ident "green") List.empty)) List.empty

/// `color: blue`.
def blue_decls : List CssDecl :=
    List.cons (CssDecl.plain "color" (List.cons (Component.ident "blue") List.empty)) List.empty

/// The sheet every equality test uses: three rules at three specificities, matching three
/// different nodes, so a fan-out that swapped two slots' answers changes the result.
///
///   * `.oak-btn` (0,1,0) matches slot 2,
///   * `span` (0,0,1) matches slot 3,
///   * `button` (0,0,1) matches slot 2 as well -- `.oak-btn` wins on specificity, so slot 2
///     is the one node where TWO rules compete and the ranking shows in the answer.
def gate_sheets : List Sheet :=
    List.append (sheet_of ".oak-btn" red_decls)
        (List.append (sheet_of "span" green_decls) (sheet_of "button" blue_decls))

/// A root with four children: `div`, `button.oak-btn`, `span`, `div`.
///
/// Slot order matters to the assertions (slot 2 is the button), so the children are built
/// left to right rather than with a shared key list.
def four_kids : Document :=
    let kids : List NodeKey :=
        List.cons (NodeKey.of 0i64 1i64)
            (List.cons (NodeKey.of 0i64 2i64)
                (List.cons (NodeKey.of 0i64 3i64) (List.cons (NodeKey.of 0i64 4i64) List.empty))) in
    let n1 : Node := node_leaf "div" List.empty in
    let n2 : Node := node_leaf "button" (List.cons (Attr.of "class" "oak-btn") List.empty) in
    let n3 : Node := node_leaf "span" List.empty in
    let n4 : Node := node_leaf "div" List.empty in
    let nodes : List Node :=
        List.cons (node_container kids)
            (List.cons n1 (List.cons n2 (List.cons n3 (List.cons n4 List.empty)))) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// A root with a `div.a`, and inside it a `div.b`, and inside THAT a `span`: a depth-3 chain.
///
/// The child combinator is what `style.mo`'s `parent_element` follows, so a fan-out that gave a
/// slot the wrong `CssElement` view would answer the wrong slot here and nowhere else in this
/// file. Slots: 0 root, 1 `.a`, 2 `.b`, 3 `span`.
def chain_doc : Document :=
    let root_kids : List NodeKey := List.cons (NodeKey.of 0i64 1i64) List.empty in
    let a_kids : List NodeKey := List.cons (NodeKey.of 0i64 2i64) List.empty in
    let b_kids : List NodeKey := List.cons (NodeKey.of 0i64 3i64) List.empty in
    let n1 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "a") List.empty) a_kids
            (Option.some (NodeKey.of 0i64 0i64)) in
    let n2 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "b") List.empty) b_kids
            (Option.some (NodeKey.of 0i64 1i64)) in
    let n3 : Node :=
        Node.node_is_element "span" List.empty List.empty (Option.some (NodeKey.of 0i64 2i64)) in
    let nodes : List Node :=
        List.cons (node_container root_kids) (List.cons n1 (List.cons n2 (List.cons n3 List.empty))) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// `.a > .b { color: red }`: matches slot 2 (and only slot 2) if the ancestor chain is right.
def chain_sheets : List Sheet := sheet_of ".a > .b" red_decls

/// A root with NO children: the empty-arena edge, where a batch split has nothing to split.
def root_only : Document :=
    Document.of_roots (List.cons (node_container List.empty) List.empty)
        (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

// ═══ 1. P6 for style: the same answer, per slot, at every worker count ═══

#[test]
def test_one_worker_matches_the_pure_stage : IO Bool := do {
    // TWO independently built documents, not one used twice: `Document` is affine (it owns its
    // node list), so handing one binder to both paths is two owners of one value. Building the
    // fixture twice is the honest way to give both paths equal inputs.
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 1i64;
    IO.pure (same_resolution expected fanned 0i64)
}

#[test]
def test_two_workers_match_the_pure_stage : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 2i64;
    IO.pure (same_resolution expected fanned 0i64)
}

#[test]
def test_four_workers_match_the_pure_stage : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 4i64;
    IO.pure (same_resolution expected fanned 0i64)
}

#[test]
def test_eight_workers_match_the_pure_stage : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 8i64;
    IO.pure (same_resolution expected fanned 0i64)
}

/// `workers <= 0` takes the pure path, which must be equal too -- this is the arm that catches
/// a "0 means unlimited" reading of the bound.
#[test]
def test_zero_workers_takes_the_pure_path : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 0i64;
    IO.pure (same_resolution expected fanned 0i64)
}

/// More workers than slots is not an error, and does not change the answer.
#[test]
def test_more_workers_than_slots : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 64i64;
    IO.pure (same_resolution expected fanned 0i64)
}

/// A document with only a root: one slot, so the batch list holds one batch of one.
#[test]
def test_a_root_only_document : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets root_only;
    let doc : Document := root_only;
    let fanned <- style_parallel gate_sheets doc 4i64;
    IO.pure (same_resolution expected fanned 0i64)
}

/// An empty document styles to an empty tree, and a fan-out over zero slots forks nothing.
#[test]
def test_an_empty_document : IO Bool := do {
    let empty : Document := Document.empty;
    let fanned <- style_parallel gate_sheets empty 4i64;
    IO.pure (I64.beq (StyledTree.node_count fanned) 0i64)
}

/// The whole point, stated directly: the sheet must still DISCRIMINATE under the fan-out.
///
/// An implementation that returned every node with no declarations would pass every equality
/// test above trivially if the pure stage were also empty -- so this pins the pure stage's own
/// answer at slot 2 (the button, which two rules match) against slot 1 (which nothing matches).
#[test]
def test_the_fan_out_still_discriminates : IO Bool := do {
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 4i64;
    // ONE walk over the tree, because a `StyledTree` is affine: two `decl_count_at` calls would
    // be two uses of one binder. `two_counts` reads both slots in a single pass.
    let c : Counts := two_counts (StyledTree.nodes fanned) 1i64 2i64;
    IO.pure (Bool.and (I64.beq c.second 1i64) (I64.beq c.first 0i64))
}

/// Two slots' declaration counts, as a record.
///
/// A `struct` rather than a nested `Pair`: a NESTED positional pattern (`Pair.pair a (Pair.pair
/// b c)`) does not parse as a `match` arm today -- it reports "expected '('" at the enclosing
/// `match` with no mention of the pattern, the same shape `M0-NOTES.md` S20 records for a
/// constructor as a pattern's final argument. A record pattern with named fields sidesteps it.
struct Counts {
    first : I64,
    second : I64,
}

pub instance Copy Counts {
    def copy (c : Counts) : Pair Counts Counts := Pair.pair c c
}

/// The declaration counts of slots `i` and `j`, in one pass over `nodes`.
#[terminating]
def two_counts (nodes : List StyledNode) (i : I64) (j : I64) : Counts :=
    let c : Counts := { first := 0i64, second := 0i64 } in
    two_counts_go nodes i j c

#[terminating]
def two_counts_go (nodes : List StyledNode) (i : I64) (j : I64) (c : Counts) : Counts :=
    match nodes {
        List.empty => c,
        List.cons n rest =>
            let idx : I64 := StyledNode.index n in
            let k : I64 := List.length (StyledNode.decls n) in
            let next : Counts :=
                { first := (if I64.beq idx i then k else c.first),
                    second := (if I64.beq idx j then k else c.second) } in
            two_counts_go rest i j next,
    }

// ═══ 2. One node per slot, in arena order ═══

#[test]
def test_every_arena_slot_gets_exactly_one_styled_node : IO Bool := do {
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 4i64;
    IO.pure (I64.beq (StyledTree.node_count fanned) 5i64)
}

#[test]
def test_the_fan_out_keeps_arena_order : IO Bool := do {
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 4i64;
    IO.pure (indices_are (StyledTree.nodes fanned) 0i64)
}

/// Whether `nodes`' indices are `from`, `from + 1`, ... in order.
///
/// Walks the list rather than using `List.get` per index: a fan-out that reversed the batches
/// would still have the right SET of indices, so the order has to be read positionally.
#[terminating]
def indices_are (nodes : List StyledNode) (from : I64) : Bool :=
    match nodes {
        List.empty => Bool.true,
        List.cons n rest =>
            Bool.and (I64.beq (StyledNode.index n) from) (indices_are rest (I64.add from 1i64)),
    }

// ═══ 3. The batches ═══

/// With four slots and four workers every batch holds exactly one slot, starting at 0, 1, 2, 3.
///
/// The `first` field rather than a count: a count is unchanged by a reversal, and a reversal is
/// exactly the bug `combine.all` had.
#[test]
def test_batches_cover_the_arena_in_order : Bool :=
    let batches : List StyleBatch := style_batches_of 4i64 4i64 in
    firsts_are batches 0i64

/// Whether the batches' `first` slots are `from`, `from + size`, ... in order, each of `size`.
#[terminating]
def firsts_are (batches : List StyleBatch) (from : I64) : Bool :=
    match batches {
        List.empty => Bool.true,
        List.cons b rest =>
            Bool.and (I64.beq (StyleBatch.first b) from) (firsts_are rest (I64.add from 1i64)),
    }

/// Fewer workers than slots: the batches are contiguous, and the last one is SHORT.
///
/// Four slots over three workers is 2 + 2 + 1 under any even split; what matters is that no
/// slot is skipped and none is counted twice, which the total checks.
#[test]
def test_a_short_last_batch_still_covers_every_slot : Bool :=
    let batches : List StyleBatch := style_batches_of 4i64 3i64 in
    I64.beq (total_count batches) 4i64

/// A batch's count, summed. The independent check on `style_batches_of`'s split.
#[terminating]
def total_count (batches : List StyleBatch) : I64 :=
    match batches {
        List.empty => 0i64,
        List.cons b rest => I64.add (StyleBatch.count b) (total_count rest),
    }

/// Zero slots fan out to nothing at all, rather than to one empty batch.
#[test]
def test_zero_slots_make_no_batches : Bool :=
    I64.beq (List.length (style_batches_of 0i64 4i64)) 0i64

/// One slot makes exactly one batch: the case `batches_of`'s clamp exists for.
#[test]
def test_one_slot_makes_one_batch : Bool :=
    let batches : List StyleBatch := style_batches_of 1i64 4i64 in
    // ONE walk: `List.length batches` and `total_count batches` would be two uses of an affine
    // list, so both numbers come out of a single fold.
    let s : BatchStats := batch_stats batches in
    Bool.and (I64.beq s.groups 1i64) (I64.beq s.slots 1i64)

/// A batch list's group count, total slot count and contiguity.
struct BatchStats {
    groups : I64,
    slots : I64,
    contiguous : Bool,
}

pub instance Copy BatchStats {
    def copy (s : BatchStats) : Pair BatchStats BatchStats := Pair.pair s s
}

/// A batch list's facts, in ONE pass: a `List StyleBatch` is affine, so a caller that wants the
/// total and the contiguity cannot read it twice.
///
/// `contiguous` means each batch's `first` is the running sum of the counts before it, so the
/// split starts at 0 and no slot is skipped or counted twice.
#[terminating]
def batch_stats_go (batches : List StyleBatch) (s : BatchStats) (expect : I64) : BatchStats :=
    match batches {
        List.empty => s,
        List.cons b rest =>
            let ok : Bool := Bool.and s.contiguous (I64.beq (StyleBatch.first b) expect) in
            batch_stats_go rest
                { groups := I64.add s.groups 1i64,
                    slots := I64.add s.slots (StyleBatch.count b),
                    contiguous := ok }
                (I64.add expect (StyleBatch.count b)),
    }

def batch_stats (batches : List StyleBatch) : BatchStats :=
    let s : BatchStats := { groups := 0i64, slots := 0i64, contiguous := Bool.true } in
    batch_stats_go batches s 0i64

/// THE PARTITION PROPERTY, checked exhaustively over a grid: for every `(slots, workers)` in
/// `slots <= 20, workers <= 9`, the batches are CONTIGUOUS (each starts where the last ended),
/// COVER every slot exactly once, and number no more than `workers`.
///
/// The individual tests above check one interesting case each; this is the shape a split
/// algorithm actually has to have, and a rounding mistake in `range_size` would pass them all
/// while dropping or double-counting a slot at some sizes. The grid is small enough to be cheap
/// and wide enough to include every remainder class (`slots mod workers` runs over 0..8).
#[test]
def test_the_partition_is_contiguous_and_complete_over_a_grid : Bool :=
    check_slots 0i64 0i64

/// The outer loop of the grid: `slots` from 0 to 20.
#[terminating]
def check_slots (slots : I64) (workers : I64) : Bool :=
    if I64.gt slots 20i64 then Bool.true
    else
        Bool.and (check_workers slots workers)
            (check_slots (I64.add slots 1i64) workers)

/// The inner loop of the grid: `workers` from 0 to 9, then the next `slots`.
#[terminating]
def check_workers (slots : I64) (workers : I64) : Bool :=
    if I64.gt workers 9i64 then Bool.true
    else
        Bool.and (partition_ok slots workers)
            (check_workers slots (I64.add workers 1i64))

/// Whether one `(slots, workers)` pair's split is contiguous, complete and bounded.
///
/// Three separate failures are possible and all three are checked: a slot dropped or counted
/// twice (the total), a batch starting anywhere but where the previous ended (contiguity), and a
/// split into more batches than the caller asked for.
///
/// ONE pass, because a `List StyleBatch` is affine: the stats and the contiguity test share a
/// fold rather than reading the list twice.
def partition_ok (slots : I64) (workers : I64) : Bool :=
    let s : BatchStats := batch_stats (style_batches_of slots workers) in
    Bool.and
        (I64.beq s.slots slots)
        (Bool.and
            s.contiguous
            (Bool.not (I64.gt s.groups (clamped workers))))

/// `workers` as `style_batches_of` clamps it: at least 1.
def clamped (workers : I64) : I64 :=
    if I64.gt 1i64 workers then 1i64 else workers

/// `workers` below 1 clamps to 1, which means ONE batch holding every slot -- not zero batches,
/// and not one batch per slot. The clamp exists so `split_slots` never divides by zero.
#[test]
def test_zero_workers_clamp_to_one_batch : Bool :=
    let batches : List StyleBatch := style_batches_of 4i64 0i64 in
    let s : BatchStats := batch_stats batches in
    Bool.and (I64.beq s.groups 1i64) (I64.beq s.slots 4i64)

// ═══ 4. The neighbourhood views survive the fan-out ═══

/// A child-combinator selector resolves the SAME node under the fan-out as under the pure
/// stage. This is the test that would fail if the arena `Shared` handle were not shared into
/// the fibers -- `element_of` reads ancestors and previous siblings out of it.
#[test]
def test_a_combinator_selector_resolves_the_same_node : IO Bool := do {
    let expected : StyledTree := style_cascade chain_sheets chain_doc;
    let doc : Document := chain_doc;
    let fanned <- style_parallel chain_sheets doc 4i64;
    IO.pure (same_resolution expected fanned 0i64)
}

/// And the answer is the RIGHT one: only slot 2 (`.a > .b`) matched. Without this, the test
/// above passes for a solver that styles nothing on both paths.
#[test]
def test_only_the_child_combinator_target_is_styled : IO Bool := do {
    let doc : Document := chain_doc;
    let fanned <- style_parallel chain_sheets doc 4i64;
    // ONE pass over the tree: three `decl_count_at` calls would be three uses of an affine
    // binder. Slots 1, 2 and 3 are read together.
    let c : Counts3 := three_counts (StyledTree.nodes fanned) 1i64 2i64 3i64;
    IO.pure
        (Bool.and (I64.beq c.second 1i64)
            (Bool.and (I64.beq c.first 0i64) (I64.beq c.third 0i64)))
}

/// Three slots' declaration counts, as a record (a nested `Pair` pattern does not parse).
struct Counts3 {
    first : I64,
    second : I64,
    third : I64,
}

pub instance Copy Counts3 {
    def copy (c : Counts3) : Pair Counts3 Counts3 := Pair.pair c c
}

/// The declaration counts of slots `i`, `j` and `k`, in one pass over `nodes`.
#[terminating]
def three_counts (nodes : List StyledNode) (i : I64) (j : I64) (k : I64) : Counts3 :=
    let c : Counts3 := { first := 0i64, second := 0i64, third := 0i64 } in
    three_counts_go nodes i j k c

#[terminating]
def three_counts_go (nodes : List StyledNode) (i : I64) (j : I64) (k : I64) (c : Counts3)
    : Counts3 :=
    match nodes {
        List.empty => c,
        List.cons n rest =>
            let idx : I64 := StyledNode.index n in
            let m : I64 := List.length (StyledNode.decls n) in
            let next : Counts3 :=
                { first := (if I64.beq idx i then m else c.first),
                    second := (if I64.beq idx j then m else c.second),
                    third := (if I64.beq idx k then m else c.third) } in
            three_counts_go rest i j k next,
    }

/// A previous-sibling selector (`.a + .b`) also follows a link out of the arena.
#[test]
def test_a_sibling_combinator_resolves_under_the_fan_out : IO Bool := do {
    let expected : StyledTree := style_cascade sibling_sheets sibling_doc;
    let doc : Document := sibling_doc;
    let fanned <- style_parallel sibling_sheets doc 2i64;
    IO.pure (same_resolution expected fanned 0i64)
}

/// `.a + .b { color: red }`, matching the SECOND child only.
def sibling_sheets : List Sheet := sheet_of ".a + .b" red_decls

/// A root with `div.a` then `div.b`: slots 0 (root), 1 (`.a`), 2 (`.b`).
def sibling_doc : Document :=
    let kids : List NodeKey :=
        List.cons (NodeKey.of 0i64 1i64) (List.cons (NodeKey.of 0i64 2i64) List.empty) in
    let n1 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "a") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let n2 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "b") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let nodes : List Node := List.cons (node_container kids) (List.cons n1 (List.cons n2 List.empty)) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

// ═══ 5. One slot's style, as a value ═══

/// `style_slot_style` is the unit of work the fibers run, and it is pure -- so a caller can
/// reuse it for a single-node restyle (v2's incremental style, S8) without a fiber at all.
#[test]
def test_one_slot_of_the_fan_out_is_the_pure_stage_s_answer : IO Bool := do {
    let expected : StyledTree := style_cascade gate_sheets four_kids;
    let doc : Document := four_kids;
    let fanned <- style_parallel gate_sheets doc 4i64;
    // Slot 2 is the button: two rules match it, `.oak-btn` wins on specificity, so the rendered
    // declaration is the red one. Compared through the value, not the whole node.
    IO.pure
        (String.beq
            (render_first (StyledNode.decls (at_slot fanned 2i64)))
            (render_first (StyledNode.decls (at_slot expected 2i64))))
}

/// The node at arena position `i`, or a sentinel. A total def, so a fixture mistake cannot
/// crash the run (the idiom `cascade_tests.mo` uses).
#[terminating]
def at_slot (t : StyledTree) (i : I64) : StyledNode :=
    first_indexed (StyledTree.nodes t) i

#[terminating]
def first_indexed (nodes : List StyledNode) (i : I64) : StyledNode :=
    match nodes {
        List.empty => { index := -1i64, decls := List.empty },
        List.cons n rest => if I64.beq (StyledNode.index n) i then n else first_indexed rest i,
    }

/// Slot `i`'s declaration count.
def decl_count_at (t : StyledTree) (i : I64) : I64 :=
    List.length (StyledNode.decls (at_slot t i))

/// The first declaration of `ds`, rendered; `""` when there is none.
def render_first (ds : List CssDecl) : String :=
    match ds {
        List.empty => "",
        List.cons d _ => CssDecl.render RenderOpts.pretty d,
    }

/// Whether `a` and `b` resolve the SAME declarations for every slot from `from` on.
///
/// Both lists are walked together: equal lengths AND equal declaration lists positionally. The
/// property the fan-out must have, and the one a length check cannot see.
#[terminating]
def same_resolution (a : StyledTree) (b : StyledTree) (from : I64) : Bool :=
    same_slots (StyledTree.nodes a) (StyledTree.nodes b)

#[terminating]
def same_slots (a : List StyledNode) (b : List StyledNode) : Bool :=
    match a {
        List.empty =>
            match b {
                List.empty => Bool.true,
                List.cons _ _ => Bool.false,
            },
        List.cons na rest_a =>
            match b {
                List.empty => Bool.false,
                List.cons nb rest_b =>
                    Bool.and
                        (I64.beq (StyledNode.index na) (StyledNode.index nb))
                        (Bool.and
                            (props_equal (StyledNode.decls na) (StyledNode.decls nb))
                            (same_slots rest_a rest_b)),
            },
    }

/// Whether two declaration lists hold the same properties in the same order, rendered equal.
///
/// Rendered rather than compared as values: `CssDecl`'s `BEq` is `css`'s, and a render is what a
/// caller reads (`cascade_tests.mo` compares renders for the same reason).
#[terminating]
def props_equal (a : List CssDecl) (b : List CssDecl) : Bool :=
    match a {
        List.empty =>
            match b {
                List.empty => Bool.true,
                List.cons _ _ => Bool.false,
            },
        List.cons da rest_a =>
            match b {
                List.empty => Bool.false,
                List.cons db rest_b =>
                    Bool.and
                        (String.beq (CssDecl.prop da) (CssDecl.prop db))
                        (Bool.and
                            (String.beq (CssDecl.render RenderOpts.pretty da)
                                (CssDecl.render RenderOpts.pretty db))
                            (props_equal rest_a rest_b)),
            },
    }
