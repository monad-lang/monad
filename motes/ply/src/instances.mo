// `Copy` instances for ply's value records.
//
// WHY THIS FILE EXISTS: `types.mo` holds the `#[derive BEq]` declarations,
// and a derive-bearing file must hold no function bodies -- the Rust
// host's meta-capture path re-checks it and loses def-signature expected
// types (`motes/tui/src/types.mo` records the rule this mote's scaffold
// inherited). An `instance` is a body, so the instances live here instead.
//
// WHY `Copy` AT ALL: these are immutable value records -- two or three
// `I64`s and a `String` -- the same shape as `motes/tui`'s `Rect`/
// `TextStyle`, which carry field-wise instances for exactly this reason.
// `Copy` licenses the checker to share a binder (the affine-by-default
// rule's one escape for a value whose duplicate IS the right duplicate);
// `init/src/copy.mo`'s own doctrine covers each one:
//
//   * `Selection`, `Change`: field-wise records of `Copy` fields, so a
//     duplicate is a copy of each field. Built by hand below, like
//     `tui`'s, because `#[derive Copy]` is not one of the derive macros
//     this repo has (`std/src/derive.mo` derives BEq/Lens/Show shapes).
//   * `Mode`: an enum whose payloads are `String`s (themselves `Copy`) and
//     `I64`s (scalars); the nullary form is a register move
//     (`motes/http`'s `Method` instance is the same reasoning), and a
//     payload form duplicates a pointer to immutable bytes. `Mode.hover`
//     carries a `String` and an `I64`, so it is the same story -- which is
//     exactly why the hover's scroll offset is a number here and not a
//     `tui` `DialogModel` (that would alias an `InputState`; see
//     `types.mo`'s note on the variant).

use lib::types {Selection, Change, Mode, Pane, SplitTree}

pub instance Copy Selection {
    def copy (s : Selection) : Pair Selection Selection :=
        let one : Selection := { anchor := s.anchor, head := s.head } in
        let two : Selection := { anchor := s.anchor, head := s.head } in
        Pair.pair one two
}

pub instance Copy Change {
    def copy (c : Change) : Pair Change Change :=
        let one : Change := { start := c.start, stop := c.stop, text := c.text } in
        let two : Change := { start := c.start, stop := c.stop, text := c.text } in
        Pair.pair one two
}

pub instance Copy Mode {
    def copy (m : Mode) : Pair Mode Mode :=
        match m {
            Mode.normal => Pair.pair Mode.normal Mode.normal,
            Mode.insert => Pair.pair Mode.insert Mode.insert,
            Mode.select => Pair.pair Mode.select Mode.select,
            Mode.command line => Pair.pair (Mode.command line) (Mode.command line),
            Mode.search q => Pair.pair (Mode.search q) (Mode.search q),
            Mode.picker q sel => Pair.pair (Mode.picker q sel) (Mode.picker q sel),
            Mode.hover text scroll =>
                Pair.pair (Mode.hover text scroll) (Mode.hover text scroll),
            Mode.confirm kind selected =>
                Pair.pair (Mode.confirm kind selected) (Mode.confirm kind selected)
        }
}

// ── the pane tree (Phase 8) ────────────────────────────────────────────────
//
// COPY IS WHAT THE AFFINE RULE ASKS FOR HERE. Splitting, closing and focusing
// each ask a `vsplit` node for its left side's `pane_count` and then recurse INTO
// that same left side -- two uses of one value. A tree of immutable records is
// precisely the thing a duplicate is sound for: `Pane` holds an `I64`, a
// `Selections` and two more `I64`s, so there is no shared mutable state anywhere
// to alias. The tree therefore gets a real deep copy rather than a byte copy,
// because a recursive value has no primitive one to reach for.

pub instance Copy Pane {
    def copy (a : Pane) : Pair Pane Pane :=
        match a {
            { doc, selections, scroll, hscroll } =>
                let one : Pane :=
                    { doc := doc, selections := selections, scroll := scroll,
                        hscroll := hscroll } in
                let two : Pane :=
                    { doc := doc, selections := selections, scroll := scroll,
                        hscroll := hscroll } in
                Pair.pair one two
        }
}

pub instance Copy SplitTree {
    def copy (a : SplitTree) : Pair SplitTree SplitTree :=
        Pair.pair (ply_tree_copy a) (ply_tree_copy a)
}

/// The deep duplicate the instance above pairs. Recursive, so it is the tree's
/// own copy rather than a field-wise one: `vsplit l r` duplicates `l` and `r`.
#[terminating]
def ply_tree_copy (a : SplitTree) : SplitTree :=
    match a {
        SplitTree.leaf pane => SplitTree.leaf (ply_pane_copy pane),
        SplitTree.vsplit l r => SplitTree.vsplit (ply_tree_copy (Shared.get (Shared.of l))) (ply_tree_copy r),
        SplitTree.hsplit l r => SplitTree.hsplit (ply_tree_copy (Shared.get (Shared.of l))) (ply_tree_copy r)
    }

/// A pane's duplicate, read once per use.
def ply_pane_copy (pane : Pane) : Pane :=
    match pane {
        { doc, selections, scroll, hscroll } =>
            { doc := doc, selections := selections, scroll := scroll, hscroll := hscroll }
    }
