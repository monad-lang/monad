// Ply's undo history: a tree of revisions, not a stack.
//
// UNDO IS SNAPSHOT MOVEMENT, NOT INVERSE CHANGES (the plan's Decision 2):
// every `Revision` holds a pointer to the whole-text rope its transaction
// produced, so undo and redo only move `History.current` -- there is no
// inverse edit to compute and none to get wrong. The `Change` list rides
// along anyway because a consumer needs deltas and not snapshots: LSP
// `didChange` (Phase 6) has to send WHAT moved, not the whole text.
//
// A BRANCH STAYS REACHABLE (the Phase 1 gate's undo/redo case): committing
// after an undo does not delete the undone child -- `revisions` is a map
// keyed by id, so the old branch is still there and `History.goto` walks to
// it. That is the whole reason the history is a tree keyed by id and not a
// list: `undo; edit` forks the tree, and a list would have thrown the
// other fork away.
//
// `time_ms` is a stamp for the later earlier/later traversal (Helix's
// `earlier`/`later`); Phase 1 commits 0 for every revision because the
// pure core has no clock -- the TUI (Phase 4) stamps transactions as they
// arrive, and the comparison this field feeds is not exercised until then.
//
// AFFINE DISCIPLINE: a `History` holds a `BTreeMap`, so it is deliberately
// not `Copy` (the absent-list doctrine), and no def below may touch the
// record twice. Every def matches the record into its fields ONCE and
// passes those fields to a helper -- the same discipline `selection.mo`
// records. The one exception is `commit`, which threads four fields; its
// helper takes exactly those four, so the record is read once there too.

use std::map {Map, BTreeMap}
use lib::types {Rope, Selections, Change, Revision, History}
use lib::selection {Selections.cursor}

/// An empty history: no revisions at all. `History.current` and
/// `History.saved` name none (`-1` is not a revision id: ids are `0..`), and
/// the first `commit` creates revision 0.
///
/// `max_revisions` starts at 0 (unbounded). `commands.mo` stamps the configured
/// value onto every history it builds, so a state that never went through a
/// command -- a test's fresh document -- keeps everything, which is what a test
/// wants.
pub def History.empty : History :=
    { revisions := BTreeMap.empty,
        current := 0 - 1,
        next_id := 0,
        saved := 0 - 1,
        max_revisions := 0 }

/// The current revision, if the history has one. `History.empty` has none;
/// every history with a commit always does.
pub def History.current_revision (h : History) : Option Revision :=
    match h {
        { revisions, current, .. } => Map.lookup current revisions
    }

/// The text at the current revision -- the whole rope, since a revision IS
/// a whole-text snapshot. An empty history answers the empty rope.
pub def History.current_rope (h : History) : Rope :=
    match History.current_revision h {
        Option.some rev => rev.rope,
        Option.none => Rope.leaf ""
    }

/// The selections at the current revision, for restoring after an undo.
pub def History.current_selections (h : History) : Selections :=
    match History.current_revision h {
        Option.some rev => rev.selections,
        Option.none => Selections.cursor 0
    }

/// Commit one transaction's result: a new revision whose parent is the
/// current one, and `current` moved to it. The caller (a transaction)
/// supplies the rope and selections AFTER the changes and the change list
/// that produced them, so the history never edits -- it only records.
///
/// A commit after an undo FORKS rather than overwrites: the undone child
/// keeps its id and stays in `revisions` (see the module header). That is
/// this function's whole contract with `History.goto`.
///
/// Returns the grown history and the new revision's id, so a caller that
/// wants the id (the LSP `didChange` version, a status line, a test) does
/// not have to read it back out.
pub def History.commit (h : History) (rope : Rope) (selections : Selections)
    (changes : List Change) (time_ms : I64) : Pair History I64 :=
    match h {
        { revisions, current, next_id, saved, max_revisions } =>
            History.commit_grown revisions current next_id saved rope selections changes time_ms
                max_revisions
    }

/// The grown history: insert the new revision, move `current` to it, bump
/// `next_id`, keep `saved` (a commit does not save), then PRUNE.
///
/// PRUNING IS THE MEMORY FIX. A `Revision` holds a whole-text rope pointer, the
/// selections, AND the change list, so an unbounded history grows by all three per
/// keystroke: a ten-thousand-edit session held ten thousand map nodes, ten
/// thousand rope paths and ten thousand change lists live. The GC cannot help,
/// because every one of them is still reachable from `revisions`.
///
/// WHAT SURVIVES A PRUNE, and each exception is load-bearing:
///
///   * the CURRENT revision -- it is the document's text;
///   * the SAVED revision -- `Document.dirty` is `current != saved`, so dropping it
///     would make a clean buffer read dirty forever, and `Space w` would never
///     clear the marker;
///   * everything at or above `next_id - max_revisions` -- the window itself.
///
/// PRUNING LOSES UNDO DEPTH, NOT CORRECTNESS: an `undo` past the oldest surviving
/// revision answers `none` and the editor reports "nothing to undo", the same value
/// it already gives at the root.
def History.commit_grown (revisions : BTreeMap I64 Revision) (current : I64) (next_id : I64)
    (saved : I64) (rope : Rope) (selections : Selections) (changes : List Change) (time_ms : I64)
    (max_revisions : I64) : Pair History I64 :=
    let rev : Revision :=
        { parent := current,
            rope := rope,
            selections := selections,
            changes := changes,
            time_ms := time_ms } in
    let kept : BTreeMap I64 Revision :=
        History.prune (Map.insert next_id rev revisions) next_id saved max_revisions in
    let grown : History :=
        { revisions := kept,
            current := next_id,
            next_id := next_id + 1,
            saved := saved,
            max_revisions := max_revisions } in
    Pair.pair grown next_id

/// Drop revisions older than the window, KEEPING `saved` and the current one.
///
/// The walk is over the map's ascending id list and stops at the first id INSIDE
/// the window (ids are ascending, so everything from there on is in), which makes a
/// steady-state commit touch only the handful of revisions that fell out -- not the
/// whole map. A `max_revisions` of 0 or less is unbounded and answers the map
/// untouched, which is the default `History.empty` carries.
def History.prune (revisions : BTreeMap I64 Revision) (current : I64) (saved : I64)
    (max_revisions : I64) : BTreeMap I64 Revision :=
    if Bool.not (0 < max_revisions)
    then revisions
    else
        // THE MAP IS READ TWICE (as the delete target and as the seed of the
        // walk), so it rides one alias -- `Map.delete` returns a new map, so the
        // two reads are the same value.
        let m := revisions in
        History.prune_go (BTreeMap.to_list m) (current - max_revisions) current saved m

/// The delete walk: prune the oldest revisions until one is inside the window.
///
/// `Map.delete` on an `I64` key is O(log n) with path copying, so the cost is
/// (evicted x log n) and zero on a map still inside its window -- the common case
/// for the first `max_revisions` edits of a session.
#[terminating]
def History.prune_go (entries : List (Pair I64 Revision)) (oldest : I64) (current : I64)
    (saved : I64) (m : BTreeMap I64 Revision) : BTreeMap I64 Revision :=
    match entries {
        List.empty => m,
        List.cons one rest =>
            match one {
                Pair.pair id _rev =>
                    // ONE ALIAS: `id` is read by the window test, the keep test and
                    // the delete. `I64` has a builtin `Copy`, but the BINDER is
                    // untyped here (the map's key type is generic at this position),
                    // which is the fail-open case the alias closes.
                    let key := id in
                    // ASCENDING ORDER, so the first revision inside the window ends
                    // the scan: every later id is inside it too.
                    if Bool.not (key < oldest)
                    then m
                    else if History.prune_keep key oldest current saved
                    then History.prune_go rest oldest current saved m
                    else History.prune_go rest oldest current saved (Map.delete key m)
            }
    }

/// Is revision `id` inside the window, or one of the two the editor cannot lose?
///
/// The window test is repeated by the caller only to STOP EARLY; this def owns the
/// whole rule so the two cannot drift.
def History.prune_keep (id : I64) (oldest : I64) (current : I64) (saved : I64) : Bool :=
    Bool.or
        (Bool.or (Bool.not (id < oldest)) (I64.beq id current))
        (I64.beq id saved)

/// Step to the current revision's parent: `u`. `Option.none` when there is
/// nothing to undo -- the current revision is the root, or the history is
/// empty -- and that is a value the caller reports, not an error.
pub def History.undo (h : History) : Option History :=
    match h {
        { revisions, current, next_id, saved, max_revisions } =>
            History.undo_from revisions current next_id saved max_revisions
    }

/// The undo step, with every field bound once: look up the current
/// revision, then move to its parent unless that parent is the sentinel
/// (a root's parent is itself -- `commit` stores `current` as the parent of
/// revision 0, which is `-1` for the empty history's first commit, i.e.
/// "no parent" -- and `-1 == current` would mean undoing an empty history,
/// which is the `none` case).
def History.undo_from (revisions : BTreeMap I64 Revision) (current : I64) (next_id : I64)
    (saved : I64) (max_revisions : I64) : Option History :=
    let revs2 := revisions in
    match Map.lookup current revs2 {
        Option.some rev =>
            match rev {
                { parent, .. } =>
                    if I64.beq parent (0 - 1)
                    then Option.none
                    else
                        // The rebuilt history OWNS the map.
                        let rebuilt : History :=
                            { revisions := revs2, current := parent,
                                next_id := next_id, saved := saved, max_revisions := max_revisions } in
                        Option.some rebuilt
            },
        Option.none => Option.none
    }

/// Step forward: `U`. From a revision reached by undo, the forward
/// direction is ambiguous once a branch exists, so this takes the NEWEST
/// child of `current` -- the largest id among revisions whose parent is the
/// current one, which is the branch the user was most recently on.
/// `Option.none` at a leaf (nothing to redo).
pub def History.redo (h : History) : Option History :=
    match h {
        { revisions, current, next_id, saved, max_revisions } =>
            History.redo_scan (BTreeMap.to_list revisions) current (0 - 1) revisions next_id saved
                max_revisions
    }

/// The scan: `entries` in ascending id order (that is `BTreeMap.to_list`'s
/// order), so the LAST child found is the newest. `best` starts at the
/// sentinel `-1`, which no real id equals; `next_id`/`saved` ride along so
/// the rebuilt history keeps them.
#[terminating]
def History.redo_scan (entries : List (Pair I64 Revision)) (cur : I64) (best : I64)
    (revisions : BTreeMap I64 Revision) (next_id : I64) (saved : I64) (max_revisions : I64)
    : Option History :=
    match entries {
        List.empty =>
            if I64.beq best (0 - 1)
            then Option.none
            else Option.some { revisions := revisions, current := best, next_id := next_id, saved := saved, max_revisions := max_revisions },
        List.cons e rest =>
            match e {
                Pair.pair id rev =>
                    if I64.beq rev.parent cur
                    then History.redo_scan rest cur id revisions next_id saved max_revisions
                    else History.redo_scan rest cur best revisions next_id saved max_revisions
            }
    }

/// Move to a named revision: the exact navigation a branch jump needs, and
/// the undo/redo movements are its special cases. `Option.none` when `id`
/// is not in the history (a caller cannot invent an id the map does not
/// hold, but `goto` is total anyway: a history API is editor-facing input).
pub def History.goto (h : History) (id : I64) : Option History :=
    match h {
        { revisions, next_id, saved, max_revisions, .. } =>
            match Map.lookup id revisions {
                Option.some _ =>
                    Option.some { revisions := revisions, current := id, next_id := next_id, saved := saved, max_revisions := max_revisions },
                Option.none => Option.none
            }
    }

/// Mark the current revision as the saved one: the dirty flag is
/// `current != saved` (Phase 4's `Space w` and `:q` refusal).
pub def History.mark_saved (h : History) : History :=
    match h {
        { revisions, current, next_id, max_revisions, .. } =>
            { revisions := revisions, current := current, next_id := next_id, saved := current,
                max_revisions := max_revisions }
    }

/// The history with its memory bound set -- `commands.mo`'s apply path stamps
/// `[history] max_revisions` here, which is how the config reaches the prune
/// without `history.mo` importing `config.mo` (that would be a module cycle).
///
/// SETTING IT DOES NOT PRUNE IMMEDIATELY: the next `commit` does, which is one edit
/// away and keeps this def a pure field write.
pub def History.with_max_revisions (h : History) (n : I64) : History :=
    { h with max_revisions := n }

/// How many revisions this history keeps, read once (0 = unbounded).
pub def History.max_revisions_of (h : History) : I64 :=
    match h { { max_revisions, .. } => max_revisions }

/// How many revisions the history currently holds -- the number a memory test
/// asserts on.
pub def History.size (h : History) : I64 :=
    match h { { revisions, .. } => List.length (BTreeMap.to_list revisions) }
