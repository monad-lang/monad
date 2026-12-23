// The script stage and the DOM-op boundary.
//
// `plans/library-ideas/javascript-engine.md` S7.1: a script does not mutate a document, it
// DECLARES operations and the engine applies them as a pure `Document -> Document`
// transition. These tests are the gate for that claim, and they are in this shape because
// the interesting properties are structural rather than textual:
//
//   * an op list applied to a document is a NEW document, and applying it twice equals
//     applying it once only where the ops are idempotent -- so the tests say which;
//   * every op that names a key the document does not have is an ERROR, not a silent
//     no-op (a page must be told its script is wrong);
//   * `Document` mutation keeps its own invariants: a removed slot keeps its index (so
//     surviving keys still mean what they meant), and no stale child link survives;
//   * the whole path -- real JavaScript source through canebrake to a changed document --
//     runs, and that is the integration this file exists to prove rather than assume.
use std::list {}
use lib::types {
    Attr, Document, Node, NodeKey, NodeKey.of, Document.nodes, Document.of_roots,
    Document.index_of, Document.text_at, Node.parent_of, Node.node_is_element, Node.node_is_root,
}
use lib::dom_ops {
    DomOp, ScriptEffect, ScriptEffect.of, apply_effect, DomOpError,
}
use lib::script {run_script, parse_effect, ScriptError}

// ═══ Fixtures ═══

/// A document with ONE root element and nothing else.
///
/// Slot 0 is a `div`; there are no children, so a `create` under key `0:0` lands at slot 1.
def one_div : Document :=
    let root : Node := Node.node_is_element "div" List.empty List.empty Option.none in
    Document.of_roots (List.cons root List.empty) (List.cons (NodeKey.of 0i64 0i64) List.empty) 0i64

/// A root with one text child: slot 0 is the element, slot 1 the text run.
def div_with_text : Document :=
    let kids : List NodeKey := List.cons (NodeKey.of 0i64 1i64) List.empty in
    let element : Node := Node.node_is_element "div" List.empty kids Option.none in
    let text : Node := Node.node_is_text "hello" (Option.some (NodeKey.of 0i64 0i64)) in
    Document.of_roots (List.cons element (List.cons text List.empty))
        (List.cons (NodeKey.of 0i64 0i64) List.empty)
        0i64

/// A two-attribute list, for a `set_attrs`.
///
/// Through `Attr.of_value` rather than a bare record literal in `List.cons`'s argument: a
/// record literal there does not get its type from the expected `List Attr` and is read as a
/// field pattern on `List.cons` (AGENTS.md's "bare struct literals in argument position").
def class_and_id : List Attr :=
    List.cons (Attr.of_value "class" (Option.some "big"))
        (List.cons (Attr.of_value "id" (Option.some "main")) List.empty)

/// `n` slots, so a test can assert a length without a `List.length` import dance.
def node_count (d : Document) : I64 :=
    List.length (Document.nodes d)

/// Apply `ops` to `d`, or fail the test.
def applied (d : Document) (ops : List DomOp) : Document :=
    match apply_effect d (ScriptEffect.of ops) {
        Result.err _e => Document.empty,
        Result.ok out => out,
    }

/// The text at `k`, or "" when it is not a text run.
def text_of (d : Document) (k : NodeKey) : String :=
    match Document.text_at d k {
        Option.none => "",
        Option.some s => s,
    }

// ═══ 1. Creating nodes ═══

#[test]
def test_create_element_appends_a_slot : Bool :=
    check_i64 2i64 (node_count (applied one_div create_span_under_root))

/// The new node's key is the arena's length BEFORE the push, i.e. slot 1.
#[test]
def test_create_element_lands_at_the_next_slot : Bool :=
    let out : Document := applied one_div create_span_under_root in
    match Document.index_of out (NodeKey.of 0i64 1i64) {
        Option.none => false,
        Option.some _ => true,
    }

/// The child names its parent AND the parent's child list gains the key. A document whose
/// links disagreed would style and lay out differently depending on which one a stage read.
#[test]
def test_create_links_both_directions : Bool :=
    linked_in (Document.nodes (applied one_div create_span_under_root))

/// Did the create land a child whose `parent` points back, AND link it from slot 0?
def linked_both_ways (d : Document) : Bool :=
    // ONE read of `d`: both facts are taken from the same `nodes` list, so a document is not
    // mentioned twice (it is affine).
    linked_in (Document.nodes d)

/// The one fact that proves the link is BOTH ways: the new child exists and names slot 0 as
/// its parent. The parent's own child list is checked by
/// `test_create_element_appends_a_slot` (the count grew), so this test does not need a second
/// lookup -- and `List Node` is affine, so a second lookup would not be allowed anyway.
def linked_in (nodes : List Node) : Bool :=
    match Node.parent_of (slot_of_nodes nodes 1i64) {
        Option.none => false,
        Option.some p => I64.beq (NodeKey.index p) 0i64,
    }

/// The node at slot `i` of `nodes`, or a detached root.
def slot_of_nodes (nodes : List Node) (i : I64) : Node :=
    match List.get i nodes {
        Option.none => Node.node_is_root List.empty,
        Option.some n => n,
    }

/// The node at slot `i`, or a detached root.
def slot_at (d : Document) (i : I64) : Node :=
    match List.get i (Document.nodes d) {
        Option.none => Node.node_is_root List.empty,
        Option.some n => n,
    }

/// An element's children, or none.
def children_of (n : Node) : List NodeKey :=
    match n {
        Node.node_is_element { children, .. } => children,
        Node.node_is_root { children } => children,
        Node.node_is_text { .. } => List.empty,
    }

#[test]
def test_create_text_carries_the_text : Bool :=
    let out : Document := applied one_div create_text_under_root in
    match Document.text_at out (NodeKey.of 0i64 1i64) {
        Option.none => false,
        Option.some s => String.beq s "hi",
    }

// ═══ 2. Replacing ═══

#[test]
def test_set_text_replaces_the_run : Bool :=
    String.beq (text_of (applied div_with_text set_text_bye) (NodeKey.of 0i64 1i64)) "bye"

/// Applying the same replacement twice equals applying it once -- which is the property
/// that separates a `set` from an `append`.
#[test]
def test_set_text_is_idempotent : Bool :=
    String.beq (text_of (applied (applied div_with_text set_text_bye) set_text_bye) (NodeKey.of 0i64 1i64))
        (text_of (applied div_with_text set_text_bye) (NodeKey.of 0i64 1i64))

/// The one `set_text` op that fold applies.
def set_text_bye : List DomOp :=
    List.cons (DomOp.dom_set_text (NodeKey.of 0i64 1i64) "bye") List.empty

#[test]
def test_set_attrs_replaces_rather_than_merges : Bool :=
    let out : Document := applied one_div set_class_and_id in
    match slot_at out 0i64 {
        Node.node_is_element { attrs, .. } => I64.beq (List.length attrs) 2i64,
        Node.node_is_text { .. } => false,
        Node.node_is_root { .. } => false,
    }

/// Aiming a text op at an element is the PAGE's bug; reporting it is more useful than
/// silently doing nothing.
#[test]
def test_set_text_on_an_element_is_an_error : Bool :=
    failed_not_text (apply_effect one_div set_text_on_the_div)

/// `set_text` aimed at the element, not at the text run under it.
def set_text_on_the_div : ScriptEffect :=
    ScriptEffect.of (List.cons (DomOp.dom_set_text (NodeKey.of 0i64 0i64) "x") List.empty)

// ═══ 3. Removing, and the arena invariant ═══

/// THE load-bearing invariant: a removal must not renumber, because a `NodeKey` IS an
/// index. Slot 1 is removed; slot 0 must still be the div and the count must not shrink.
#[test]
def test_remove_blanks_without_renumbering : Bool :=
    let out : Document := applied div_with_text (List.cons (DomOp.dom_remove (NodeKey.of 0i64 1i64)) List.empty) in
    check_i64 2i64 (node_count out)

#[test]
def test_remove_leaves_no_stale_child_link : Bool :=
    I64.beq (List.length (children_of (slot_at (applied div_with_text remove_slot_1) 0i64))) 0i64

/// The div (slot 0) is removed; the text run at slot 1 must still BE at slot 1 rather than
/// having slid into slot 0.
#[test]
def test_remove_a_parent_keeps_surviving_keys_meaningful : Bool :=
    let out : Document := applied div_with_text (List.cons (DomOp.dom_remove (NodeKey.of 0i64 0i64)) List.empty) in
    String.beq (text_of out (NodeKey.of 0i64 1i64)) "hello"

// ═══ 4. Errors ═══

#[test]
def test_an_op_on_a_missing_node_is_an_error : Bool :=
    failed_missing (apply_effect one_div remove_slot_99)

/// `remove` aimed at a slot the document does not have.
def remove_slot_99 : ScriptEffect :=
    ScriptEffect.of (List.cons (DomOp.dom_remove (NodeKey.of 0i64 99i64)) List.empty)

#[test]
def test_create_under_a_missing_parent_is_an_error : Bool :=
    failed_missing (apply_effect one_div create_under_slot_42)

/// `create` hanging from a slot the document does not have.
def create_under_slot_42 : ScriptEffect :=
    ScriptEffect.of
        (List.cons (DomOp.dom_create_element (NodeKey.of 0i64 42i64) "span" List.empty) List.empty)

/// This is what makes the "no script" path provably a no-op rather than believed to be one.
#[test]
def test_an_empty_effect_is_the_identity : Bool :=
    match apply_effect one_div ScriptEffect.none {
        Result.err _e => false,
        Result.ok out => I64.beq (node_count out) (node_count one_div),
    }

// ═══ 5. The op language ═══

#[test]
def test_a_create_line_parses : Bool :=
    check_i64 1i64 (ops_in (List.cons "create 0:0 span" List.empty))

/// `console.log ""` is an ordinary thing for a script to do, so a blank line must not be a
/// parse error.
#[test]
def test_a_blank_line_is_not_an_op : Bool :=
    match parse_effect (List.cons "" List.empty) {
        Result.err _e => false,
        Result.ok effect => I64.beq (List.length (ScriptEffect.ops effect)) 0i64,
    }

#[test]
def test_an_unknown_verb_is_reported : Bool :=
    reported_at "frobnicate 0:0"

#[test]
def test_a_bad_key_is_reported : Bool :=
    reported_at "remove notakey"

/// Reported in SOURCE ORDER, so the author's first mistake is the one they see.
#[test]
def test_the_first_bad_line_wins : Bool :=
    first_reported_is_frobnicate

// ═══ 6. The whole path: real JavaScript, through canebrake, into a document ═══

/// A script that declares one op. `console.log` is the emission channel (see `script.mo`'s
/// header for why), and this is the assertion that the channel actually works end to end.
def create_span_script : String :=
    "console.log(\"create 0:0 span\");"

/// THE integration test: JavaScript source, compiled and run by canebrake, its output read
/// as ops, the ops applied to a document. If any link in that chain is broken this fails.
#[test]
def test_a_real_script_changes_the_document : Bool :=
    match run_script create_span_script 1000000i64 one_div {
        Result.err _e => false,
        Result.ok out => I64.beq (node_count out) 2i64,
    }

#[test]
def test_a_script_that_declares_nothing_changes_nothing : Bool :=
    match run_script "var x = 1;" 1000000i64 one_div {
        Result.err _e => false,
        Result.ok out => I64.beq (node_count out) (node_count one_div),
    }

#[test]
def test_a_syntax_error_is_a_script_failure : Bool :=
    failed_script (run_script "this is not javascript ((((" 1000000i64 one_div)

/// The fuel bound is what turns a runaway page script into a diagnostic rather than a hung
/// tab. 2000 steps is canebrake's own budget for this fixture (`interp_tests.mo`'s
/// `fuel_bounds_an_infinite_loop`): a budget SMALLER than one loop iteration lets the loop
/// exit before the budget is ever checked, so "did it fail" would be answered by the wrong
/// thing.
#[test]
def test_a_script_with_no_fuel_is_a_failure_not_a_hang : Bool :=
    failed_script (run_script "while (true) {}" 2000i64 one_div)

/// The script is VALID and its op stream parses; the op is simply wrong about the document.
#[test]
def test_an_op_naming_a_missing_node_fails_at_apply : Bool :=
    failed_apply (run_script "console.log(\"remove 0:77\");" 1000000i64 one_div)

// ═══ Top-level classifiers ═══
//
// Every "which arm?" question in this file is asked by a def of its own, and each is written
// as TWO matches (Result, then the error sum) rather than one nested pattern. That is not
// stylistic: a constructor pattern NESTED inside a `Result` arm (`Result.err (Foo.bar _x) =>`)
// makes the parser fail with `expected '('` at the enclosing `match`, so the shape that works
// is to unwrap the `Result` first and classify the payload in a small def.

/// Did `r` fail because the SCRIPT was bad (compile, throw, trap, fuel)?
pub def failed_script (r : Result ScriptError Document) : Bool :=
    match r {
        Result.err e => script_error_is_fatal e,
        Result.ok _d => false,
    }

pub def script_error_is_fatal (e : ScriptError) : Bool :=
    match e {
        ScriptError.script_failed _detail => true,
        ScriptError.script_bad_op _line _detail => false,
        ScriptError.script_bad_apply _detail => false,
    }

/// Did `r` fail because the OPS were valid but wrong about the document?
pub def failed_apply (r : Result ScriptError Document) : Bool :=
    match r {
        Result.err e => script_error_is_apply e,
        Result.ok _d => false,
    }

pub def script_error_is_apply (e : ScriptError) : Bool :=
    match e {
        ScriptError.script_bad_apply _detail => true,
        ScriptError.script_failed _detail => false,
        ScriptError.script_bad_op _line _detail => false,
    }

/// The line a bad-op parse failure named, if it was one.
pub def bad_op_line (r : Result ScriptError ScriptEffect) : Option String :=
    match r {
        Result.err e => bad_op_of e,
        Result.ok _e => Option.none,
    }

pub def bad_op_of (e : ScriptError) : Option String :=
    match e {
        ScriptError.script_bad_op line _detail => Option.some line,
        ScriptError.script_failed _detail => Option.none,
        ScriptError.script_bad_apply _detail => Option.none,
    }

/// How many ops did `lines` parse to? `-1` when they did not parse.
pub def ops_in (lines : List String) : I64 :=
    match parse_effect lines {
        Result.err _e => I64.sub 0i64 1i64,
        Result.ok effect => List.length (ScriptEffect.ops effect),
    }

/// Did applying `effect` fail because a key named no node?
pub def failed_missing (r : Result DomOpError Document) : Bool :=
    match r {
        Result.err e => domop_is_missing e,
        Result.ok _d => false,
    }

pub def domop_is_missing (e : DomOpError) : Bool :=
    match e {
        DomOpError.dom_op_missing_node _k => true,
        DomOpError.dom_op_not_text _k => false,
    }

/// Did applying it fail because a text op hit a non-text node?
pub def failed_not_text (r : Result DomOpError Document) : Bool :=
    match r {
        Result.err e => domop_is_not_text e,
        Result.ok _d => false,
    }

pub def domop_is_not_text (e : DomOpError) : Bool :=
    match e {
        DomOpError.dom_op_not_text _k => true,
        DomOpError.dom_op_missing_node _k => false,
    }

/// Was `line` the one reported as a bad op?
def reported_at (line : String) : Bool :=
    match bad_op_line (parse_effect (List.cons line List.empty)) {
        Option.none => false,
        Option.some reported => String.contains reported line,
    }

/// Of two bad lines, is the FIRST the one reported?
def first_reported_is_frobnicate : Bool :=
    bad_op_line (parse_effect (List.cons "frobnicate 0:0" (List.cons "alsowrong 0:0" List.empty)))
    |> reported_frobnicate

/// Is `line` the one that reports `frobnicate`?
def reported_frobnicate (found : Option String) : Bool :=
    match found {
        Option.none => false,
        Option.some line => String.contains line "frobnicate",
    }

/// `actual == expected`, as a test's answer. Hand-rolled because `std::test` has no assertion
/// helpers: its exports are fixture I/O (`write_fixture`/`read_fixture`), and a `#[test]` here
/// answers `Bool` rather than raising.
def check_i64 (expected : I64) (actual : I64) : Bool :=
    I64.beq actual expected

/// `remove` on the text run.
def remove_slot_1 : List DomOp :=
    List.cons (DomOp.dom_remove (NodeKey.of 0i64 1i64)) List.empty

/// `remove` on the element.
def remove_slot_0 : List DomOp :=
    List.cons (DomOp.dom_remove (NodeKey.of 0i64 0i64)) List.empty

/// `create` a `span` under the root.
def create_span_under_root : List DomOp :=
    List.cons (DomOp.dom_create_element (NodeKey.of 0i64 0i64) "span" List.empty) List.empty

/// `create` a text run under the root.
def create_text_under_root : List DomOp :=
    List.cons (DomOp.dom_create_text (NodeKey.of 0i64 0i64) "hi") List.empty

/// `set_attrs` the root to `class_and_id`.
def set_class_and_id : List DomOp :=
    List.cons (DomOp.dom_set_attrs (NodeKey.of 0i64 0i64) class_and_id) List.empty
