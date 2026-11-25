// Ply's transactions: how a `List Change` becomes a new document.
//
// A TRANSACTION IS THE ONE EDITING FUNNEL (the plan's §1 note): every
// editing surface -- keystrokes, the TUI's commands, LSP edits -- goes
// through this module, so the invariant holds wherever an edit came from:
//
//   * changes are validated BEFORE anything moves: sorted by `start`,
//     non-overlapping, inside the text, and every offset lands on a UTF-8
//     character boundary;
//   * a rejected transaction leaves the document UNTOUCHED (the plan's
//     UTF-8-offsets risk: an agent's `Change` may carry an offset inside a
//     multi-byte sequence, and producing invalid text is the failure mode
//     this rejects instead);
//   * one transaction bumps `Document.version` exactly once, commits ONE
//     history revision, and maps every selection through every change.
//
// THE ORDER IS RIGHT-TO-LEFT (highest `stop` first): every change's
// offsets are in the OLD text's coordinates, so applying the LAST change
// first leaves the earlier changes' coordinates valid -- the same reason
// `selection.mo`'s mapping folds left-to-right over the same list. Both
// sides consume one sorted list and agree by construction.

use init::shared {Shared}
use lib::types {Rope, Selections, Change, History}
use lib::rope {Rope.replace, Rope.bytes, Rope.char_start}
use lib::selection {Selections.map_through_changes}
use lib::model {Document}
use lib::history {History.commit}
use lib::instances {}

/// Why a transaction was rejected -- a value, not a string, so a caller can
/// word it without parsing its own messages.
pub type Rejection {
    /// `start` outside `[0, bytes]`.
    out_of_bounds (start : I64),
    /// `stop` before `start`.
    inverted (start : I64) (stop : I64),
    /// A later change begins before an earlier one ends: unsorted or
    /// overlapping. Both changes are named.
    overlap (first : I64) (second : I64),
    /// An offset lands inside a multi-byte UTF-8 sequence. The offending
    /// offset is named.
    splits_char (off : I64)
}

/// Apply a whole transaction. The document out is a NEW value (rope,
/// history, version all moved), the SELECTIONS out are the input's mapped
/// through every change, and neither is touched by a rejection -- the
/// caller's `Result.err` handling is the whole story, there is no cleanup.
///
/// SELECTIONS ARE AN ARGUMENT AND A RESULT, NOT A FIELD. They belong to a VIEW
/// (a pane), and a document is shared by every view that shows it -- two panes
/// on one buffer have two carets. When this function read them off the document
/// it could only ever map whichever caret happened to be stored, which is why
/// `Phase 8` had to move them out before splits could work.
///
/// Validating FIRST and applying after is what makes "untouched on
/// rejection" free: a half-applied edit list would need an undo to roll
/// back, and the check costs one pass that the apply pass needs anyway.
pub def Transaction.apply (doc : Document) (selections : Selections) (changes : List Change)
    : Result Rejection (Pair Document Selections) :=
    // Both reads -- the rope the validate pass checks and the document the
    // apply pass consumes -- share one handle; the document is an immutable
    // record over persistent structures, so a borrow is the honest share.
    let shared : Shared Document := Shared.of doc in
    let view : Document := Shared.get shared in
    let shared_changes : Shared (List Change) := Shared.of changes in
    match view {
        { rope, .. } =>
            match Transaction.validate rope (Shared.get shared_changes) {
                Result.err why => Result.err why,
                Result.ok _ =>
                    Result.ok
                        (Transaction.apply_validated view selections (Shared.get shared_changes))
            }
    }

/// Validate the change list against the rope: every offset inside the
/// text, every pair ordered and disjoint, every offset on a character
/// boundary. One left-to-right pass carrying the previous change's
/// `stop`; `Result.ok unit` means the list is applyable as-is.
pub def Transaction.validate (rope : Rope) (changes : List Change) : Result Rejection Unit :=
    Transaction.validate_go rope changes (0 - 1)

#[terminating]
def Transaction.validate_go (rope : Rope) (changes : List Change) (prev_stop : I64)
    : Result Rejection Unit :=
    match changes {
        List.empty => Result.ok unit,
        List.cons ch rest =>
            if Bool.not (Transaction.bounded rope ch)
            then Result.err (Rejection.out_of_bounds ch.start)
            // Adjacency is LEGAL: half-open ranges that touch
            // (`prev_stop == ch.start`) share no byte, so the rejection is
            // only when the later change starts strictly before the earlier
            // one ends.
            else if ch.start < prev_stop
            then Result.err (Rejection.overlap prev_stop ch.start)
            else if Bool.not (Rope.char_start rope ch.start)
            then Result.err (Rejection.splits_char ch.start)
            else if Bool.not (Rope.char_start rope ch.stop)
            then Result.err (Rejection.splits_char ch.stop)
            else Transaction.validate_go rope rest ch.stop
    }

/// Both ends of the change exist and are ordered: `0 <= start <= stop <=
/// bytes`. Written with `Bool.not`/`I64.lt` because `<=` is not bound. An
/// inverted change (`stop < start`) fails this, and the validate pass
/// reports it as `out_of_bounds` -- the one rejection that gets its own
/// wording, since a caller computing offsets wrong is exactly the caller
/// that needs the number back.
def Transaction.bounded (rope : Rope) (ch : Change) : Bool :=
    Bool.not (ch.start < 0)
        && Bool.not (Rope.bytes rope < ch.stop)
        && Bool.not (ch.stop < ch.start)

/// The apply pass, for a list `validate` accepted. Applies right-to-left
/// (highest offsets first), maps every selection through the whole list,
/// commits exactly one revision, bumps the version exactly once.
def Transaction.apply_validated (doc : Document) (selections : Selections)
    (changes : List Change) : Pair Document Selections :=
    match doc {
        { path, rope, history, language, version, .. } =>
            Transaction.apply_fields path rope selections history language version changes
    }

/// The apply, with every field bound once by the caller's pattern.
def Transaction.apply_fields (path : Option String) (rope : Rope) (selections : Selections)
    (history : History) (language : String) (version : I64) (changes : List Change)
    : Pair Document Selections :=
    // Three reads of the change list (rope, selections, history) share one
    // handle -- the same reasoning as `Transaction.apply`'s doc share.
    let shared_changes : Shared (List Change) := Shared.of changes in
    let new_rope : Rope := Transaction.apply_changes rope (Shared.get shared_changes) in
    let new_selections : Selections :=
        Selections.map_through_changes selections (Shared.get shared_changes) in
    Transaction.apply_commit path language version new_rope new_selections history
        (Shared.get shared_changes)

/// The commit step, split out so `new_selections` is bound once by the
/// caller's `let` and read once here.
///
/// THE REVISION STILL RECORDS THE SELECTIONS, even though the document no
/// longer holds them: that is the UNDO record, and a pane restoring a caret on
/// `u` reads it from there. `History` is the one place selections outlive a
/// keystroke.
def Transaction.apply_commit (path : Option String) (language : String) (version : I64)
    (rope : Rope) (selections : Selections) (history : History) (changes : List Change)
    : Pair Document Selections :=
    let shared_sel : Shared Selections := Shared.of selections in
    match History.commit history rope (Shared.get shared_sel) changes 0 {
        // The new document OWNS the selections; `Shared.get shared_sel`
        // would store a view of them (`borrowed_value_escapes`).
        Pair.pair grown _ =>
            Pair.pair
                (grown_document path language version rope grown)
                selections
    }

/// The document a commit produces: the fields the caller supplies, the
/// history position `History.commit` answered, and NO diagnostics.
///
/// ITS OWN DEF, AND AN ANNOTATED LET, BECAUSE A BARE STRUCT LITERAL IS READ
/// WRONG IN ARGUMENT POSITION. The Rust host resolves `Pair.pair { ... } x` as
/// a PROJECTION of `{ ... }` and reports "`Pair.pair` has no field named
/// `diagnostics`" -- once per instantiation, which is why the count was 17
/// rather than 1. The repo's recorded remedy for that shape is exactly this:
/// bind the literal to an annotated local, or (here) give it a def with a
/// declared return type.
///
/// AN EDIT DROPS THE DIAGNOSTICS. A diagnostic's byte offsets were placed
/// against the text as it was, and an edit moves the text under them -- so
/// carrying the list through would paint an underline at an offset that no
/// longer means what the server said. Nothing republishes until the next
/// `didChange`'s answer arrives, which is exactly the window this empties for.
def grown_document (path : Option String) (language : String) (version : I64)
    (rope : Rope) (history : History) : Document :=
    let doc : Document :=
        { path := path,
            rope := rope,
            history := history,
            language := language,
            version := version + 1,
            diagnostics := List.empty } in
    doc

/// Apply every change to the rope, highest-offset change first.
#[terminating]
def Transaction.apply_changes (rope : Rope) (changes : List Change) : Rope :=
    match changes {
        List.empty => rope,
        List.cons ch rest =>
            let later := Transaction.apply_changes rope rest in
            Rope.replace later ch.start ch.stop ch.text
    }
