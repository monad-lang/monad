/// The pane tree: how the text area is divided, and which view sits where.
///
/// A SPLIT IS A TREE, NOT A PAIR OF BOXES. Two panes is the easy case and the
/// one a pair of fields expresses, but three side by side with one of them
/// stacked is not: `:sp` inside a column has to nest. A tree makes every layout
/// expressible with one shape, and makes `:only` -- "collapse everything back to
/// the focused pane" -- a single leaf.
///
/// WHAT A PANE OWNS, AND WHY IT IS ONLY THIS. A pane is a VIEW onto a buffer:
/// which buffer, from where (the caret), and at what offset (the scroll). The
/// buffer itself -- its rope, its history, its version -- belongs to
/// `EditorState.docs` and is shared by every pane showing it. That division is
/// the whole point of Phase 8: two panes on one file must show one text with two
/// carets.
///
/// THE CARET HERE SHADOWS `EditorState.selections`. Step A put one caret per
/// buffer on the state, which is right for a single view; a pane needs its own
/// even when the buffer repeats, so a pane carries `selections` and `focus`
/// copies the focused pane's out to the state (and back on a focus change). The
/// state's entry stays the one the editor's motions read, so `commands.mo` did
/// not have to learn about panes at all.
use init::shared {Shared}
use lib::types {Selections, Pane, SplitTree}
use lib::instances {}
use lib::model {EditorState, EditorState.active_of, EditorState.with_active,
    EditorState.selections_of, EditorState.with_selections}
use lib::selection {Selections.cursor}

/// A tree with one pane, focused.
pub def split_single (doc : I64) (selections : Selections) : SplitTree :=
    let pane : Pane := pane_on doc selections in
    SplitTree.leaf pane

/// The panes, left-to-right then top-to-bottom -- the order `Ctrl-w w` cycles in
/// and the order focus indices are counted in, so "the next pane" always means
/// the next one on screen.
#[terminating]
pub def panes_of (tree : SplitTree) : List Pane :=
    match tree {
        SplitTree.leaf pane => List.cons pane List.empty,
        SplitTree.vsplit l r => List.append (panes_of l) (panes_of r),
        SplitTree.hsplit l r => List.append (panes_of l) (panes_of r)
    }

/// How many panes the tree holds.
def pane_count (tree : SplitTree) : I64 := List.length (panes_of tree)

/// The tree with the `i`th pane's `f` applied -- focus, scroll, or a document
/// switch, addressed by the index `panes_of` counts in.
#[terminating]
pub def with_pane_at (tree : SplitTree) (i : I64) (f : Pane -> Pane) : SplitTree :=
    match tree {
        SplitTree.leaf pane => if i < 1 then SplitTree.leaf (f pane) else SplitTree.leaf pane,
        SplitTree.vsplit l r =>
            if i < pane_count l
            then SplitTree.vsplit (with_pane_at l i f) r
            else SplitTree.vsplit l (with_pane_at r (i - pane_count l) f),
        SplitTree.hsplit l r =>
            if i < pane_count l
            then SplitTree.hsplit (with_pane_at l i f) r
            else SplitTree.hsplit l (with_pane_at r (i - pane_count l) f)
    }

/// The `i`th pane, or the first when the index is out of range.
#[terminating]
pub def pane_at (tree : SplitTree) (i : I64) : Option Pane :=
    match tree {
        SplitTree.leaf pane => if i < 1 then Option.some pane else Option.none,
        SplitTree.vsplit l r =>
            if i < pane_count l
            then pane_at l i
            else pane_at r (i - pane_count l),
        SplitTree.hsplit l r =>
            if i < pane_count l
            then pane_at l i
            else pane_at r (i - pane_count l)
    }

/// The tree with pane `i` -- AND ONLY IT. `:only`'s rule, and the one operation
/// a tree makes trivially correct: a pair of boxes has no way to say it.
pub def only_pane_at (tree : SplitTree) (i : I64) : SplitTree :=
    match pane_at tree i {
        Option.some pane => SplitTree.leaf pane,
        Option.none => tree
    }

/// `tree` split at its focused pane: the focused leaf becomes
/// `direction` with the focused pane on the left and `fresh` on the right.
///
/// SPLITTING A LEAF IS A REPLACEMENT, so the new view starts where the old one
/// was looking -- `fresh` is built from the focused pane by the caller, which is
/// how `:vsp` opens on the same buffer at the same place and `Ctrl-w v` then
/// behaves like every other editor's.
#[terminating]
def split_focused_go (tree : SplitTree) (i : I64) (horizontal : Bool) (fresh : Pane)
    : SplitTree :=
    match tree {
        SplitTree.leaf pane =>
            if i < 1
            then split_make horizontal (SplitTree.leaf pane) (SplitTree.leaf fresh)
            else SplitTree.leaf pane,
        SplitTree.vsplit l r =>
            if i < pane_count l
            then SplitTree.vsplit (split_focused_go l i horizontal fresh) r
            else SplitTree.vsplit l (split_focused_go r (i - pane_count l) horizontal fresh),
        SplitTree.hsplit l r =>
            if i < pane_count l
            then SplitTree.hsplit (split_focused_go l i horizontal fresh) r
            else SplitTree.hsplit l (split_focused_go r (i - pane_count l) horizontal fresh)
    }

/// The constructor for a direction. `horizontal` is "stacked", which is the
/// word's confusion and not mine: a *horizontal* split draws a horizontal DIVIDER,
/// which stacks. Named `horizontal` because that is how `:sp`'s row reads, and
/// `hsplit` because the tree's constructors say how the CHILDREN sit.
def split_make (horizontal : Bool) (l : SplitTree) (r : SplitTree) : SplitTree :=
    if horizontal then SplitTree.hsplit l r else SplitTree.vsplit l r

/// The tree split at pane `i`.
pub def split_focused (tree : SplitTree) (i : I64) (horizontal : Bool) (fresh : Pane)
    : SplitTree :=
    split_focused_go tree i horizontal fresh

/// The tree with pane `i` removed, its sibling promoted into its place.
///
/// THE SIBLING PROMOTION IS WHY A TREE IS REQUIRED. Removing a leaf from
/// `vsplit (vsplit a b) c` must give `vsplit a c` or `vsplit b c` -- never a
/// three-way node with a hole -- so the recursion answers "the sibling" at the
/// level where the leaf was found and lets each ancestor keep its shape.
///
/// THE LAST PANE CANNOT BE REMOVED: `none` says so, and the caller refuses
/// rather than leaving an editor with nowhere to draw. That is `Ctrl-w c`'s own
/// rule in every editor that has the chord.
pub def close_pane_at (tree : SplitTree) (i : I64) : Option SplitTree :=
    if I64.beq (pane_count tree) 1
    then Option.none
    else Option.some (close_pane_go tree i)

/// The removal itself, for a tree known to hold more than one pane.
#[terminating]
def close_pane_go (tree : SplitTree) (i : I64) : SplitTree :=
    match tree {
        SplitTree.leaf _ => tree,
        SplitTree.vsplit l r =>
            if i < pane_count l
            then close_in_left (vsplit_make true) l r i
            else close_in_right (vsplit_make true) l r i,
        SplitTree.hsplit l r =>
            if i < pane_count l
            then close_in_left (vsplit_make false) l r i
            else close_in_right (vsplit_make false) l r i
    }

/// Rebuild a `vsplit`/`hsplit` node after removing a pane from its LEFT side.
///
/// `#[terminating]` because it recurses through a FUNCTION PARAMETER: the close
/// is parameterized by the constructor so the left and right halves share one
/// body, and the checker cannot see that `l` is a subterm of the node when the
/// call goes through `mk`. Well-founded all the same -- each call is on a smaller
/// tree.
/// A left side that becomes a single pane REPLACES the node with its sibling:
/// that is the promotion, and it is why this cannot be written as a field update.
#[terminating]
def close_in_left (mk : SplitTree -> SplitTree -> SplitTree) (l : SplitTree) (r : SplitTree)
    (i : I64) : SplitTree :=
    if I64.beq (pane_count l) 1
    then r
    else mk (close_pane_go l i) r

/// The same for the right side.
#[terminating]
def close_in_right (mk : SplitTree -> SplitTree -> SplitTree) (l : SplitTree) (r : SplitTree)
    (i : I64) : SplitTree :=
    if I64.beq (pane_count r) 1
    then l
    else mk l (close_pane_go r (i - pane_count l))

/// `vsplit` or `hsplit` as a function, so the close recursion is written once.
def vsplit_make (vertical : Bool) : SplitTree -> SplitTree -> SplitTree :=
    if vertical then SplitTree.vsplit else SplitTree.hsplit

/// A pane looking at `doc`, with the given caret -- the fresh half of a split.
pub def pane_on (doc : I64) (selections : Selections) : Pane :=
    { doc := doc, selections := selections, scroll := 0, hscroll := 0 }

/// A pane with its document switched -- `:e` inside a split.
pub def pane_with_doc (pane : Pane) (doc : I64) : Pane :=
    { pane with doc := doc, selections := Selections.cursor 0 }

/// A pane with its caret replaced.
pub def pane_with_selections (pane : Pane) (sel : Selections) : Pane :=
    { pane with selections := sel }

/// A pane with its scroll replaced.
pub def pane_with_scroll (pane : Pane) (line : I64) : Pane :=
    { pane with scroll := line }

/// A pane with its horizontal scroll replaced.
pub def pane_with_hscroll (pane : Pane) (col : I64) : Pane :=
    { pane with hscroll := col }

/// The buffer a pane is showing.
pub def pane_doc (pane : Pane) : I64 := match pane { { doc, .. } => doc }

/// A pane's caret.
pub def pane_selections (pane : Pane) : Selections :=
    match pane { { selections, .. } => selections }

/// A pane's scroll.
pub def pane_scroll (pane : Pane) : I64 := match pane { { scroll, .. } => scroll }

/// A pane's horizontal scroll.
pub def pane_hscroll (pane : Pane) : I64 := match pane { { hscroll, .. } => hscroll }

// ── removing a buffer (`:bd`) ─────────────────────────────────────────────
//
// CLOSING A BUFFER SHIFTS EVERY LATER BUFFER'S INDEX DOWN, and a pane stores its
// buffer AS AN INDEX (not a path, so a scratch buffer is expressible). So the
// tree has to be told, or a pane would silently start showing the neighbour of
// the file it was in -- the classic off-by-one a buffer list invites.
//
// WHICH PANE GOES. Every pane showing the closed buffer goes with it: leaving one
// pointed at index `i` would mean it now shows whatever slid into that slot, and
// the user never asked to look at that file. The last pane is never removed --
// the editor always draws something -- so when EVERY pane shows the closed
// buffer, the remaining one keeps pane 0's geometry and takes over the buffer
// that slides into the closed slot.

/// `tree` with `doc` removed and every higher index shifted down. `none` when
/// every pane showed `doc` (the caller then keeps one pane).
pub def tree_without_doc (tree : SplitTree) (doc : I64) : Option SplitTree :=
    let kept : List Pane := pane_list_without_doc (panes_of tree) doc in
    match kept {
        List.empty => Option.none,
        List.cons first rest =>
            // AN ANNOTATED LOCAL, because a bare struct literal in tail position
            // is the two-host inference hazard this mote records elsewhere.
            let seed : SplitTree := SplitTree.leaf first in
            Option.some (tree_vsplit_all seed rest)
    }

/// The panes that are NOT showing `doc`, in screen order.
#[terminating]
def pane_list_without_doc (ps : List Pane) (doc : I64) : List Pane :=
    match ps {
        List.empty => List.empty,
        List.cons one rest =>
            if I64.beq (pane_doc one) doc
            then pane_list_without_doc rest doc
            else List.cons (pane_shifted one doc) (pane_list_without_doc rest doc)
    }

/// A pane with its buffer index shifted down when it came after `removed`.
pub def pane_shifted (pane : Pane) (removed : I64) : Pane :=
    let at : I64 := pane_doc pane in
    if at > removed
    then pane_with_doc_at pane (at - 1)
    else pane

/// The same pane at another buffer index, WITHOUT resetting the caret -- a shift
/// is not a document switch, so the place in the buffer is still the place.
pub def pane_with_doc_at (pane : Pane) (doc : I64) : Pane :=
    { pane with doc := doc }

/// A right-leaning `vsplit` chain over `ps`: the tree rebuilt from a flat list.
///
/// THE SHAPE IS NOT THE ORIGINAL ONE, and that is a deliberate simplification: a
/// close already re-shapes a tree (`close_pane_at` promotes siblings), so a tree
/// rebuilt from its surviving panes is the same class of answer. The pane ORDER
/// is what a reader sees and what `Ctrl-w w` walks, and that is preserved.
#[terminating]
def tree_vsplit_all (acc : SplitTree) (ps : List Pane) : SplitTree :=
    match ps {
        List.empty => acc,
        List.cons one rest =>
            tree_vsplit_all (SplitTree.vsplit acc (SplitTree.leaf one)) rest
    }

// ── focus, and the bridge to the state's own caret ────────────────────────

/// The pane tree when the editor is split, or `none` -- the field `EditorState`
/// holds, read through the model's accessor (an `EditorState` record pattern on a
/// struct holding a history is the hazard `model.mo` records).
pub def tree_of (st : EditorState) : Option SplitTree := EditorState.split_of st

/// The focused pane, or `none` when the editor is unsplit.
pub def focused_pane (tree : SplitTree) (i : I64) : Option Pane := pane_at tree i

/// The state's caret and window, written INTO the focused pane.
///
/// THE STATE IS STILL THE EDITOR'S OWN CARET AND WINDOW. Every motion and every
/// scroll in `commands.mo` moves `EditorState.selections`/`scroll`/`hscroll`; none
/// of them knows about panes. After a keystroke the focused pane must agree with
/// the state, or the next `Ctrl-w w` would leave a stale caret -- and a stale
/// WINDOW -- behind on screen.
///
/// THE FOUR TRAVEL TOGETHER (which buffer, the caret, the window's line and column)
/// because the view reads all four off the same pane: a pane whose caret came from
/// the state but whose scroll did not would draw the new caret against the old
/// window, and a pane whose BUFFER INDEX did not follow `active` would show the
/// buffer you just left.
pub def pane_from_state (st : EditorState) (tree : SplitTree) (i : I64) : SplitTree :=
    with_pane_at tree i (fn (p : Pane) =>
        pane_from_state_one (EditorState.active_of st) (EditorState.selections_of st)
            (EditorState.scroll_of st) (EditorState.hscroll_of st) p)

/// One pane restated from the state's four view values -- WHICH BUFFER, the caret,
/// the window's line and its column.
///
/// THE BUFFER INDEX IS PART OF THE VIEW STATE, and leaving it out was a real bug:
/// `:bn`/`:bp`/`:e`/a picker accept all move `EditorState.active`, and the focused
/// pane kept pointing at the OLD index, so it went on showing the buffer you had
/// just left while every command operated on the new one. The pane's index is a view
/// value like the caret, so it travels through the same bridge.
///
/// A SEPARATE DEF so the closure above reads the state four times and the pane once,
/// which is what the affine rule asks for.
def pane_from_state_one (doc : I64) (sel : Selections) (line : I64) (col : I64)
    (p : Pane) : Pane :=
    let with_doc : Pane := pane_with_doc_at p doc in
    let with_sel : Pane := pane_with_selections with_doc sel in
    let with_line : Pane := pane_with_scroll with_sel line in
    pane_with_hscroll with_line col

/// The state with its caret AND window TAKEN FROM the focused pane -- the other
/// direction, after a focus change: `Ctrl-w w` must land the editor where the pane
/// it just focused was looking, caret and scroll alike.
///
/// THE SCROLL IS PART OF "WHERE IT WAS LOOKING". A pane scrolled to line 400 in a
/// different buffer would otherwise hand the editor a caret at line 400 with a
/// window still at line 0 -- the clamp would drag the window, so the visible
/// result would be right, but the state would have briefly disagreed with the pane
/// about the window, and `Ctrl-w w` back would land on the wrong rows.
pub def state_follows_pane (st : EditorState) (tree : SplitTree) (i : I64) : EditorState :=
    match pane_at tree i {
        Option.none => st,
        Option.some pane =>
            // THE PANE IS DESTRUCTURED ONCE, not read four times through its
            // accessors. `Pane` carries a `Copy` instance, but the checker
            // attributes a binder bound from a GENERIC constructor field with
            // the constructor's DECLARED field type (`A`) rather than the
            // scrutinee's instantiated one, so `Option Pane`'s payload is
            // judged affine no matter what instance `Pane` has
            // (`plans/type-system/univalence.md`'s "the affine walk cannot see
            // a match binder's real type"). One destructuring is one read of
            // the binder and gives the four fields as ordinary locals, which
            // no rule counts.
            match pane {
                { doc, selections, scroll, hscroll } =>
                    let focused : EditorState :=
                        EditorState.with_active st doc in
                    let with_sel : EditorState :=
                        EditorState.with_selections focused selections in
                    let with_line : EditorState :=
                        EditorState.with_scroll with_sel scroll in
                    EditorState.with_hscroll with_line hscroll
            }
    }

/// The FOCUSED pane's window, as `(line, col)` -- what a scroll command moves, and
/// the read the split view needs for a pane that is NOT the focused one.
///
/// The `Option` matters: an unsplit editor has no tree, and `commands.mo` then
/// moves the state's own scroll (which is what an unsplit frame draws). A split
/// editor answers the focused pane's stored values.
pub def focused_scroll (tree : SplitTree) (i : I64) : Option (Pair I64 I64) :=
    match pane_at tree i {
        Option.none => Option.none,
        // DESTRUCTURED ONCE for the reason `state_follows_pane` states: two
        // accessor reads of a `Pane` bound out of `Option` are two uses of an
        // affine binder as far as the checker can tell.
        Option.some pane =>
            match pane {
                { scroll, hscroll, .. } => Option.some (Pair.pair scroll hscroll)
            }
    }
