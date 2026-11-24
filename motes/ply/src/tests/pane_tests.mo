/// Phase 8's pane-tree gate: the model that makes splits possible.
///
/// THE GATE THAT MATTERS IS `test_two_panes_hold_independent_carets`. Everything
/// else here is structure -- how a tree nests, closes and collapses -- but that
/// one is the reason Step A moved selections off the document: with the caret on
/// the buffer, two panes showing one file shared a caret and `:vsp` on the open
/// file was incoherent.
use init::shared {Shared}
use lib::types {Selections, Pane, SplitTree}
use lib::selection {Selections.cursor, Selections.span, Selections.primary_sel}
use lib::pane {panes_of, pane_at, with_pane_at, only_pane_at, split_focused,
    split_single, close_pane_at, pane_on, pane_doc, pane_selections,
    pane_scroll, pane_hscroll, pane_with_scroll, pane_with_hscroll,
    pane_with_selections, pane_from_state, state_follows_pane}
use lib::model {Document, Document.of_text, EditorState, EditorState.init,
    EditorState.with_selections, EditorState.selections_of, EditorState.with_active,
    EditorState.active_of, EditorState.with_split, EditorState.split_of,
    EditorState.with_focus, EditorState.focus_of}

/// A pane on `doc` with its caret at `off`.
def pt_pane (doc : I64) (off : I64) : Pane := pane_on doc (Selections.cursor off)

/// The caret of pane `i`, or -1.
def pt_caret (tree : SplitTree) (i : I64) : I64 :=
    match pane_at tree i {
        Option.none => 0 - 1,
        Option.some pane =>
            match Selections.primary_sel (pane_selections pane) {
                Option.some s => s.head,
                Option.none => 0 - 1
            }
    }

/// How many panes a tree holds, without importing the private counter.
def pt_count (tree : SplitTree) : I64 := List.length (panes_of tree)

/// A two-pane vertical tree over one buffer, carets at 1 and 5.
def pt_two_on_one : SplitTree :=
    let left : Pane := pt_pane 0 1 in
    let right : Pane := pt_pane 0 5 in
    split_focused (SplitTree.leaf left) 0 false right

// ── the gate ────────────────────────────────────────────────────────────

/// TWO PANES ON ONE BUFFER HOLD INDEPENDENT CARETS -- the whole point of the
/// phase. Both panes name document 0, and moving one leaves the other where it
/// was.
#[test]
def test_two_panes_hold_independent_carets : Bool :=
    let moved : SplitTree := with_pane_at pt_two_on_one 1
        (fn (p : Pane) => pane_with_selections p (Selections.cursor 9)) in
    Bool.and (I64.beq (pt_caret moved 0) 1) (I64.beq (pt_caret moved 1) 9)

/// Both panes name the SAME buffer, which is what makes the test above about one
/// buffer shown twice rather than two buffers.
#[test]
def test_both_panes_name_the_same_buffer : Bool :=
    match pane_at pt_two_on_one 0 {
        Option.none => false,
        Option.some a =>
            match pane_at pt_two_on_one 1 {
                Option.none => false,
                Option.some b => I64.beq (pane_doc a) (pane_doc b)
            }
    }

// ── structure ───────────────────────────────────────────────────────────

/// A split adds one pane on the right, and the left keeps its caret -- `:vsp`
/// grows the tree without disturbing the view you were in.
#[test]
def test_a_split_adds_one_pane_on_the_right : Bool :=
    Bool.and (I64.beq (pt_count pt_two_on_one) 2) (I64.beq (pt_caret pt_two_on_one 0) 1)

/// Panes are counted left-to-right by `panes_of`, so "the next pane" means the
/// next one on screen.
#[test]
def test_pane_order_is_screen_order : Bool :=
    let left : Pane := pt_pane 0 1 in
    let mid : Pane := pt_pane 0 2 in
    let right : Pane := pt_pane 0 3 in
    let nested : SplitTree :=
        SplitTree.vsplit (SplitTree.leaf left)
            (SplitTree.vsplit (SplitTree.leaf mid) (SplitTree.leaf right)) in
    Bool.and (I64.beq (pt_caret nested 0) 1)
        (Bool.and (I64.beq (pt_caret nested 1) 2) (I64.beq (pt_caret nested 2) 3))

/// A three-pane NESTED tree is expressible and addressable -- the case a pair of
/// fields cannot hold, and the reason a tree was chosen over two fields.
#[test]
def test_a_nested_tree_addresses_every_pane : Bool :=
    let a : SplitTree := SplitTree.leaf (pt_pane 0 1) in
    let b : SplitTree := SplitTree.leaf (pt_pane 0 2) in
    let c : SplitTree := SplitTree.leaf (pt_pane 0 3) in
    let nested : SplitTree := SplitTree.vsplit a (SplitTree.hsplit b c) in
    let moved : SplitTree := with_pane_at nested 2
        (fn (p : Pane) => pane_with_selections p (Selections.cursor 7)) in
    Bool.and (I64.beq (pt_count moved) 3) (I64.beq (pt_caret moved 2) 7)

// ── closing and `:only` ─────────────────────────────────────────────────

/// Closing a pane promotes its sibling: three panes in a row become two, with the
/// survivors' carets intact.
#[test]
def test_closing_a_pane_promotes_its_sibling : Bool :=
    let a : SplitTree := SplitTree.leaf (pt_pane 0 1) in
    let b : SplitTree := SplitTree.leaf (pt_pane 0 2) in
    let c : SplitTree := SplitTree.leaf (pt_pane 0 3) in
    let nested : SplitTree :=
        SplitTree.vsplit (SplitTree.vsplit a b) c in
    match close_pane_at nested 1 {
        Option.none => false,
        Option.some fewer =>
            let shared : Shared SplitTree := Shared.of fewer in
            Bool.and (I64.beq (pt_count (Shared.get shared)) 2)
                (I64.beq (pt_caret (Shared.get shared) 1) 3)
    }

/// The LAST pane cannot be closed: an editor with nowhere to draw would be worse
/// than a refused command, so `close_pane_at` answers `none` and the caller
/// reports it.
#[test]
def test_the_last_pane_cannot_be_closed : Bool :=
    match close_pane_at (SplitTree.leaf (pt_pane 0 1)) 0 {
        Option.none => true,
        Option.some _ => false
    }

/// `:only` collapses the tree to the focused pane and nothing else.
#[test]
def test_only_keeps_the_focused_pane : Bool :=
    let a : SplitTree := SplitTree.leaf (pt_pane 0 1) in
    let b : SplitTree := SplitTree.leaf (pt_pane 0 2) in
    let c : SplitTree := SplitTree.leaf (pt_pane 0 3) in
    let collapsed : SplitTree := only_pane_at (SplitTree.vsplit a (SplitTree.vsplit b c)) 2 in
    Bool.and (I64.beq (pt_count collapsed) 1) (I64.beq (pt_caret collapsed 0) 3)

// ── scroll is per pane ──────────────────────────────────────────────────

/// SCROLL IS PER PANE, which is the other half of "a pane is a view": two panes on
/// one buffer can look at different parts of it.
#[test]
def test_scroll_is_per_pane : Bool :=
    let first : SplitTree := with_pane_at pt_two_on_one 0 (fn (p : Pane) => pane_with_scroll p 40) in
    let both : SplitTree := with_pane_at first 1 (fn (p : Pane) => pane_with_scroll p 7) in
    match pane_at both 0 {
        Option.none => false,
        Option.some a =>
            match pane_at both 1 {
                Option.none => false,
                Option.some b =>
                    Bool.and (I64.beq (pane_scroll a) 40) (I64.beq (pane_scroll b) 7)
            }
    }

/// Horizontal scroll is per pane too, for the same reason.
#[test]
def test_hscroll_is_per_pane : Bool :=
    let first : SplitTree :=
        with_pane_at pt_two_on_one 1 (fn (p : Pane) => pane_with_hscroll p 12) in
    match pane_at first 1 {
        Option.none => false,
        Option.some b => I64.beq (pane_hscroll b) 12
    }

// ── the state bridge ────────────────────────────────────────────────────

/// `pane_from_state` writes the editor's caret into the focused pane: after any
/// keystroke, the pane on screen must agree with the state or a focus change
/// would leave a stale caret behind.
#[test]
def test_the_focused_pane_takes_the_states_caret : Bool :=
    let st : EditorState := EditorState.with_selections (pt_state "abcdef") (Selections.cursor 4) in
    let synced : SplitTree := pane_from_state st pt_two_on_one 0 in
    Bool.and (I64.beq (pt_caret synced 0) 4) (I64.beq (pt_caret synced 1) 5)

/// `state_follows_pane` moves the editor's caret AND the active buffer to the
/// pane being focused -- `Ctrl-w w` must land where the pane was looking.
#[test]
def test_focus_takes_the_panes_caret_and_buffer : Bool :=
    let st : EditorState := pt_state "abcdef" in
    let focused : EditorState := state_follows_pane st pt_two_on_one 1 in
    Bool.and (I64.beq (pt_state_caret focused) 5) (I64.beq (EditorState.active_of focused) 0)

/// The caret a state holds.
def pt_state_caret (st : EditorState) : I64 :=
    match Selections.primary_sel (EditorState.selections_of st) {
        Option.some s => s.head,
        Option.none => 0 - 1
    }

/// A state over one buffer.
def pt_state (text : String) : EditorState :=
    EditorState.init (Document.of_text text) 24 80

// ── a split over two buffers ────────────────────────────────────────────

/// Splitting on a DIFFERENT buffer is expressible: panes name documents by index,
/// so a split can show `a.mo` and `b.mo` at once.
#[test]
def test_a_split_can_show_two_buffers : Bool :=
    let st : EditorState :=
        EditorState.with_doc_added (pt_state "aaa") (Document.of_file "/b.mo" "bbb\n") in
    let left : Pane := pt_pane 0 0 in
    let right : Pane := pt_pane 1 0 in
    let tree : SplitTree := split_focused (SplitTree.leaf left) 0 false right in
    let focused : EditorState := state_follows_pane st tree 1 in
    I64.beq (EditorState.active_of focused) 1
