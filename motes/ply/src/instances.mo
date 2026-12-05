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

use init::shared {Shared}
use lib::types {ConfirmKind, Selection, Change, Mode, Pane, SplitTree}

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

/// `ConfirmKind` is `Copy` because `Mode.confirm` carries it and `Mode` is
/// `Copy` -- the reason `types.mo` gives for the type existing at all ("its own
/// type so the mode stays comparable and `Copy`"), which was promised there and
/// never provided here.
///
/// IT EARNS ITS KEEP AT EVERY `Shared.get`. Reading a payload-carrying mode's
/// kind twice needs two reads of one `Shared` handle, and a `Shared.get` result
/// is a borrowed VIEW: it may be read but not stored, returned or handed to an
/// owning parameter (`borrowed_value_escapes`). A `Copy` payload can simply be
/// copied where it is, which is what makes `Mode.confirm`'s kind usable in the
/// arms that rebuild the mode.
pub instance Copy ConfirmKind {
    def copy (k : ConfirmKind) : Pair ConfirmKind ConfirmKind :=
        match k {
            ConfirmKind.quit => Pair.pair ConfirmKind.quit ConfirmKind.quit
        }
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
                Pair.pair (Mode.confirm kind selected) (Mode.confirm kind selected),
            Mode.help from selected scroll =>
                Pair.pair (Mode.help from selected scroll) (Mode.help from selected scroll),
            Mode.browser query selected =>
                Pair.pair (Mode.browser query selected) (Mode.browser query selected),
            Mode.complete prefix_start selected =>
                Pair.pair (Mode.complete prefix_start selected) (Mode.complete prefix_start selected)
        }
}

// ── the pane tree (Phase 8) ────────────────────────────────────────────────
//
// COPY IS WHAT THE AFFINE RULE ASKS FOR, at a dozen sites. Every tree walk asks a
// node for its left side's `pane_count` and then recurses INTO that side; under
// the affine rule that is two uses of one value. A tree of immutable records is
// precisely the thing a duplicate is sound for -- `Pane` holds an `I64`, a
// `Selections`, and two more `I64`s, so there is no mutable state to alias and a
// deep copy is observationally a `memcpy`.
//
// THE RECURSION IS DEFINED BEFORE THE INSTANCES, with its `#[terminating]`, so the
// checker sees the well-founded walk rather than a superclass it has to solve.
#[terminating]
def ply_tree_copy (a : SplitTree) : SplitTree :=
    match a {
        SplitTree.leaf pane => SplitTree.leaf (ply_pane_copy pane),
        SplitTree.vsplit l r => split_two false l r,
        SplitTree.hsplit l r => split_two true l r
    }

/// The two children of a node, each copied. Split out so the copy reads each
/// child once (`ply_tree_copy`'s call is the only use).
#[terminating]
def split_two (stacked : Bool) (l : SplitTree) (r : SplitTree) : SplitTree :=
    let left : Shared SplitTree := Shared.of l in
    let right : Shared SplitTree := Shared.of r in
    if stacked
    then SplitTree.hsplit (ply_tree_copy (Shared.get left)) (ply_tree_copy (Shared.get right))
    else SplitTree.vsplit (ply_tree_copy (Shared.get left)) (ply_tree_copy (Shared.get right))

/// One pane restated -- the value the two copies share.
def ply_pane_copy (pane : Pane) : Pane :=
    match pane {
        { doc, selections, scroll, hscroll } =>
            { doc := doc, selections := selections, scroll := scroll, hscroll := hscroll }
    }

pub instance Copy Pane {
    def copy (a : Pane) : Pair Pane Pane :=
        Pair.pair (ply_pane_copy a) (ply_pane_copy a)
}

pub instance Copy SplitTree {
    def copy (a : SplitTree) : Pair SplitTree SplitTree :=
        Pair.pair (ply_tree_copy a) (ply_tree_copy a)
}
