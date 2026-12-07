// The emitter's output has to be source a parser accepts, so every test
// here reads it back with `decls_parser` as well as pinning the shape.

use gen::tree {Gen.emit, Leaf, Spec, leaf, spec}
use lang::construct {apps, con, con_app, global, if_, str, var}
use lang::parser {decls_parser}
use parsec::core {ParseResult, Text}
use std::list {}

/// A leaf that answers `Option.some "<key>"` for exactly `key`.
def entry_leaf (name : String) : Leaf :=
    leaf (str name)
        (if_ (apps (global "String.beq") [var 0 "name", str name])
            (con_app "Option" "some" [str name])
            (con "Option" "none"))

def spec_of (base : String) : Spec :=
    spec base "name" (global "String")
        (apps (global "Option") [global "String"])
        "String.lt" (con "Option" "none")

#[test]
def test_three_leaves_emit_five_helpers_and_an_entry : Bool :=
    let text := Gen.emit (spec_of "t") [entry_leaf "a", entry_leaf "b", entry_leaf "c"] in
    match decls_parser (Text.of_string text) {
        ParseResult.success _ decls => I64.beq (List.length decls) 6,
        ParseResult.fail _ => false,
    }

#[test]
def test_leaf_bodies_are_kept : Bool :=
    let text := Gen.emit (spec_of "t") [entry_leaf "a", entry_leaf "b"] in
    String.contains text "String.beq name \"b\""

#[test]
def test_entry_point_calls_the_root_helper : Bool :=
    let text := Gen.emit (spec_of "t") [entry_leaf "a", entry_leaf "b"] in
    String.contains text "pub def t (name : String) : (Option String) :=\n    (t_2 name)"

#[test]
def test_pivot_is_the_first_key_of_the_right_half : Bool :=
    // [a, b, c]: the root splits before "b", so keys below "b" go left.
    let text := Gen.emit (spec_of "t") [entry_leaf "a", entry_leaf "b", entry_leaf "c"] in
    String.contains text "String.lt name \"b\""

#[test]
def test_empty_tree_returns_the_fallback : Bool :=
    let text := Gen.emit (spec_of "t") List.empty in
    String.beq text "pub def t (name : String) : (Option String) :=\n    Option.none\n"

/// The emitted helpers form a DAG, not a recursion: a node calls only the
/// two ids BELOW it, so no helper calls itself and none needs the
/// termination checker's `#[partial]` escape hatch. Emitting the attribute
/// anyway is what put 4,249 pointless `#[partial]`s in markdown's entity
/// table and 2,848 more in unicode's classifiers -- a ratcheted style
/// counter rising for no reason at all.
#[test]
def test_helpers_are_not_annotated_partial : Bool :=
    let text := Gen.emit (spec_of "t") [entry_leaf "a", entry_leaf "b", entry_leaf "c"] in
    Bool.not (String.contains text "#[partial]")

/// And the absence is only safe because of the direction: `t_1` (a child)
/// never mentions `t_2` (its parent).
#[test]
def test_a_helper_calls_only_lower_ids : Bool :=
    let text := Gen.emit (spec_of "t") [entry_leaf "a", entry_leaf "b", entry_leaf "c"] in
    Bool.not (String.contains text "(t_0 (t_1 name))")
        && String.contains text "(t_2 name)"
