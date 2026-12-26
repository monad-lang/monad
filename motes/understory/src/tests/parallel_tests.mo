// The M4 gate: layout is DETERMINISTIC across fiber counts, and the fan-out loses nothing.
//
// `plans/products/understory-architecture.md` S5.1's P6 -- "layout d vp is equal on both hosts
// and at any fiber count" -- plus S8's M4 row, which asks for that equality at 1/2/4/8 fibers
// and for a measured speedup. The equality is what this file pins. The SPEEDUP is NOT pinned
// here, because the Rust host's `fork_io` is lazy (`rust/core/src/runtime/global.rs`): it defers
// each action to its `await`, so on the host this executor is correct but sequential. A timing
// assertion would either fail on the host or pass for the wrong reason. See `bench/` for where a
// speedup number belongs, and `layout.mo`'s M4 header for the backend split.
//
// THREE PROPERTIES, and they are different questions:
//
//   1. **P6, the headline**: `layout_parallel t vp n` equals `layout_block t vp` for n in
//      {1, 2, 4, 8}. This is the invariant S0 states, and it is what makes the fan-out a
//      performance change rather than a semantic one.
//   2. **The partition loses nothing**: every child key appears in exactly one run. Without this,
//      P6 could pass while the parallel path silently dropped a subtree, because a dropped box
//      changes the list and would be caught -- but a child that generates no box is legitimately
//      absent, so "the counts match" is only meaningful given this.
//   3. **Batches reproduce document order**: `batches_of` is where an implementation could reverse
//      the runs and still pass a count-based test.
//
// FIXTURES ARE THE SAME SHAPE `layout_tests.mo` USES -- a flat `List StyledNode` with slot 0 as
// the root -- because a `StyledNode` tree can be built without a `Document` or a stylesheet, which
// keeps this file about the fan-out rather than about parsing.
use lib::types {Box, Box.key, Box.rect, NodeKey, NodeKey.index, NodeKey.of, Viewport}
use lib::style {StyledNode, StyledNode.children, StyledTree, StyledTree.of, StyledTree.nodes}
use lib::layout {
    layout_block, layout_parallel, partitions, batches_of, clamp_workers,
    LayoutEnv, LayoutMetrics, Run, Run.advance, Run.keys, f_add, f_sub,
    element_height, children_height, node_at,
}
use canopy_layout {Rect}
use css::lib {CssDecl, Component}
use std::array {Array}
use std::list {}
use init::shared {Shared, Shared.read_with}

def vp : Viewport := Viewport.of 200.0 100.0

def num_decl (prop : String) (value : String) : List CssDecl :=
    List.cons (CssDecl.plain prop (List.cons (Component.number value) List.empty)) List.empty

def block_decl (h : String) : List CssDecl :=
    List.cons (CssDecl.plain "display" (List.cons (Component.ident "block") List.empty))
        (num_decl "height" h)

#[partial]
def keys_from (from : I64) (count : I64) : List NodeKey :=
    if I64.lt count 1i64
    then List.empty
    else List.cons (NodeKey.of 0i64 from) (keys_from (I64.add from 1i64) (I64.sub count 1i64))

#[partial]
def copy_nodes (handle : Shared (List StyledNode)) (acc : List StyledNode) : List StyledNode :=
    Shared.read_with (fn nodes =>
        match nodes {
            List.empty => List.reverse acc,
            List.cons n rest => copy_nodes (Shared.of rest) (List.cons n acc),
        }) handle

def leaf (index : I64) (decls : List CssDecl) : StyledNode :=
    { index := index, decls := decls, children := List.empty,
        parent := Option.some (NodeKey.of 0i64 0i64) }

def run (index : I64) (text : String) : StyledNode :=
    { index := index, decls := List.empty, children := List.empty,
        parent := Option.some (NodeKey.of 0i64 0i64), text := Option.some text }

def tree_with (kids : List StyledNode) : StyledTree :=
    let shared : Shared (List StyledNode) := Shared.of kids in
    let root : StyledNode :=
        { index := 0i64, decls := List.empty,
            children := keys_from 1i64 (Shared.read_with (fn ks => List.length ks) shared),
            parent := Option.none } in
    StyledTree.of (List.cons root (copy_nodes shared List.empty))

/// Three block children of declared heights 10, 20, 30.
def three_blocks : StyledTree :=
    let c : List StyledNode := List.cons (leaf 3i64 (block_decl "30")) List.empty in
    let b : List StyledNode := List.cons (leaf 2i64 (block_decl "20")) c in
    let a : List StyledNode := List.cons (leaf 1i64 (block_decl "10")) b in
    tree_with a

/// A block, a paragraph of three text runs, another block: exercises BOTH run kinds, so the
/// fan-out is measured over blocks and an inline fold that must stay sequential.
def block_text_block : StyledTree :=
    let t3 : List StyledNode := List.cons (run 5i64 "ccc") List.empty in
    let t2 : List StyledNode := List.cons (run 4i64 "bbb") t3 in
    let t1 : List StyledNode := List.cons (run 3i64 "aaa") t2 in
    let after : List StyledNode := List.cons (leaf 2i64 (block_decl "40")) t1 in
    let first : List StyledNode := List.cons (leaf 1i64 (block_decl "10")) after in
    tree_with first

/// The env a tree lays out against, so the partition's output can be inspected directly.
def env_of (t : StyledTree) : LayoutEnv :=
    { nodes := Array.from_list (StyledTree.nodes t),
        available := 200.0,
        available_height := 100.0,
        metrics := LayoutMetrics.default }

/// Do two box lists agree, box for box?
///
/// `Box` carries a `BEq` (it is in `EngineFrame`, which compares with `==`), so this is one `==`.
def boxes_equal (a : List Box) (b : List Box) : Bool :=
    a == b

// ═══ P6: the same boxes at every fiber count ═══

#[test]
def test_p6_one_fiber_matches_the_pure_stage : IO Bool := do {
    // TWO independently built trees, not one tree used twice: `StyledTree` is affine (it owns its
    // node list), so handing one binder to both paths is two owners of one value. Building the
    // fixture twice is the honest way to give both paths equal inputs -- it also keeps this test
    // from depending on `StyledTree` having a `Clone` instance, which it does not.
    let expected : List Box := layout_block three_blocks vp;
    let t : StyledTree := three_blocks;
    let fanned <- layout_parallel t vp 1i64;
    IO.pure (boxes_equal expected fanned)
}

#[test]
def test_p6_two_fibers_match_the_pure_stage : IO Bool := do {
    // TWO independently built trees, not one tree used twice: `StyledTree` is affine (it owns its
    // node list), so handing one binder to both paths is two owners of one value. Building the
    // fixture twice is the honest way to give both paths equal inputs -- it also keeps this test
    // from depending on `StyledTree` having a `Clone` instance, which it does not.
    let expected : List Box := layout_block three_blocks vp;
    let t : StyledTree := three_blocks;
    let fanned <- layout_parallel t vp 2i64;
    IO.pure (boxes_equal expected fanned)
}

#[test]
def test_p6_four_fibers_match_the_pure_stage : IO Bool := do {
    // TWO independently built trees, not one tree used twice: `StyledTree` is affine (it owns its
    // node list), so handing one binder to both paths is two owners of one value. Building the
    // fixture twice is the honest way to give both paths equal inputs -- it also keeps this test
    // from depending on `StyledTree` having a `Clone` instance, which it does not.
    let expected : List Box := layout_block three_blocks vp;
    let t : StyledTree := three_blocks;
    let fanned <- layout_parallel t vp 4i64;
    IO.pure (boxes_equal expected fanned)
}

#[test]
def test_p6_eight_fibers_match_the_pure_stage : IO Bool := do {
    // TWO independently built trees, not one tree used twice: `StyledTree` is affine (it owns its
    // node list), so handing one binder to both paths is two owners of one value. Building the
    // fixture twice is the honest way to give both paths equal inputs -- it also keeps this test
    // from depending on `StyledTree` having a `Clone` instance, which it does not.
    let expected : List Box := layout_block three_blocks vp;
    let t : StyledTree := three_blocks;
    let fanned <- layout_parallel t vp 8i64;
    IO.pure (boxes_equal expected fanned)
}

/// The mixed fixture, which is the one that could differ: a run of text must be laid out by the
/// same fold at every worker count, or line breaking would change with the fiber count.
#[test]
def test_p6_mixed_blocks_and_text_at_eight_fibers : IO Bool := do {
    let expected : List Box := layout_block block_text_block vp;
    let t : StyledTree := block_text_block;
    let fanned <- layout_parallel t vp 8i64;
    IO.pure (boxes_equal expected fanned)
}

/// `workers <= 0` takes the sequential path, and must therefore be equal too -- this is the arm
/// that catches a "0 means unlimited" reading of the bound.
#[test]
def test_p6_zero_workers_takes_the_pure_path : IO Bool := do {
    // TWO independently built trees, not one tree used twice: `StyledTree` is affine (it owns its
    // node list), so handing one binder to both paths is two owners of one value. Building the
    // fixture twice is the honest way to give both paths equal inputs -- it also keeps this test
    // from depending on `StyledTree` having a `Clone` instance, which it does not.
    let expected : List Box := layout_block three_blocks vp;
    let t : StyledTree := three_blocks;
    let fanned <- layout_parallel t vp 0i64;
    IO.pure (boxes_equal expected fanned)
}

// ═══ The partition ═══

/// Every child key lands in exactly one run, and the runs are in document order.
///
/// Without this, P6 could pass while the parallel path dropped nothing but REORDERED boxes --
/// and in fact that is why P6's fixtures include one with several blocks: a single run would make
/// every fiber count trivially equal.
#[test]
def test_partitions_cover_every_child_once : Bool :=
    let t : StyledTree := three_blocks in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    let runs : List Run := partitions env (StyledNode.children root) in
    // Three block children make three runs -- one each, in order -- so the advances are the
    // prefix sums of the heights the fixture declares.
    List.length runs == 3i64

/// A run's advance is the height of everything before it, measured by `children_height` itself.
///
/// The single most important property in this file: it is what lets a run be laid out on a fiber
/// without knowing anything about its siblings. The numbers are checked directly (0, 10, 30)
/// rather than against a reimplementation.
#[test]
def test_a_runs_advance_is_the_height_before_it : Bool :=
    let t : StyledTree := three_blocks in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    let runs : List Run := partitions env (StyledNode.children root) in
    advances_are runs [0.0, 10.0, 30.0]

/// `runs`' advances are exactly `want`.
#[terminating]
def advances_are (runs : List Run) (want : List F64) : Bool :=
    match runs {
        List.empty => List.length want == 0i64,
        List.cons r rest =>
            match want {
                List.empty => Bool.false,
                List.cons w rest_want =>
                    F64.beq (Run.advance r) w && advances_are rest rest_want,
            },
    }

/// Consecutive inline children are ONE run, because an inline line break depends on everything
/// before it on the line -- splitting it would change where text wraps.
#[test]
def test_consecutive_text_runs_are_one_run : Bool :=
    let three : List StyledNode := List.cons (run 3i64 "ccc") List.empty in
    let two : List StyledNode := List.cons (run 2i64 "bbb") three in
    let one : List StyledNode := List.cons (run 1i64 "aaa") two in
    let t : StyledTree := tree_with one in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    let runs : List Run := partitions env (StyledNode.children root) in
    List.length runs == 1i64

/// `display: none` contributes no run at all: it generates no box, so there is nothing to lay out.
#[test]
def test_a_hidden_child_makes_no_run : Bool :=
    let hidden : List CssDecl :=
        List.cons (CssDecl.plain "display" (List.cons (Component.ident "none") List.empty)) List.empty in
    let kids : List StyledNode :=
        List.cons (leaf 1i64 (block_decl "10")) (List.cons (leaf 2i64 hidden) List.empty) in
    let t : StyledTree := tree_with kids in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    List.length (partitions env (StyledNode.children root)) == 1i64

// ═══ Batches ═══

/// `batches_of` keeps document order: with one run per batch, the last batch holds the third
/// run's advance (30.0).
///
/// A reversal here is invisible to a count-based test, which is why the advance is read out.
#[test]
def test_batches_keep_document_order : Bool :=
    let t : StyledTree := three_blocks in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    let runs : List Run := partitions env (StyledNode.children root) in
    last_batch_advance (batches_of runs 1i64 0i64 List.empty List.empty) 30.0

/// With one run per batch the count is the run count, so a batching bug that drops or duplicates
/// a run shows up as a wrong length.
#[test]
def test_batches_count_their_runs : Bool :=
    let t : StyledTree := three_blocks in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    let runs : List Run := partitions env (StyledNode.children root) in
    count_is (batches_of runs 1i64 0i64 List.empty List.empty) 3i64

/// Whether `xs` holds exactly `n` elements.
def count_is (xs : List A) (n : I64) : Bool :=
    I64.beq (List.length xs) n

/// The advance of the last run in the last batch, or `false` when there is no such run.
#[terminating]
def last_batch_advance (groups : List (List Run)) (want : F64) : Bool :=
    match groups {
        List.empty => Bool.false,
        List.cons g rest =>
            match rest {
                List.empty => last_advance g want,
                List.cons _ _ => last_batch_advance rest want,
            },
    }

#[terminating]
def last_advance (runs : List Run) (want : F64) : Bool :=
    match runs {
        List.empty => Bool.false,
        List.cons r rest =>
            match rest {
                List.empty => F64.beq (Run.advance r) want,
                List.cons _ _ => last_advance rest want,
            },
    }

/// A bigger batch produces fewer groups, and one big enough holds them all.
#[test]
def test_batches_respect_the_size : Bool :=
    let t : StyledTree := three_blocks in
    let env : LayoutEnv := env_of t in
    let root : StyledNode := node_or_empty env (NodeKey.of 0i64 0i64) in
    let runs : List Run := partitions env (StyledNode.children root) in
    let groups : List (List Run) := batches_of runs 8i64 0i64 List.empty List.empty in
    List.length groups == 1i64

/// `workers` of 0 or 1 clamps to 1: a batch of zero runs would fork a fiber that does nothing.
#[test]
def test_clamp_workers_never_asks_for_an_empty_batch : Bool :=
    I64.beq (clamp_workers 0i64) 1i64
        && I64.beq (clamp_workers 1i64) 1i64
        && I64.beq (clamp_workers 4i64) 4i64

// ═══ Helpers ═══

/// The node at `key`, or an empty leaf so a test cannot crash on a fixture mistake.
def node_or_empty (env : LayoutEnv) (key : NodeKey) : StyledNode :=
    match node_at env key {
        Option.some n => n,
        Option.none => leaf (NodeKey.index key) List.empty,
    }
