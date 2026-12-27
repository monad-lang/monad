// Phase 1's transaction gate: the editing funnel's contract.
//
// THE VERSION PIN: `Document.version` bumps EXACTLY once per applied
// transaction and NOT AT ALL on a rejected one -- the number LSP
// `didChange` (Phase 6) compares, so a double bump or a rejection that moved
// the document would surface there as a stale-version bug. Rejection cases assert the document is UNTOUCHED (text and
// version both), because "rejected" must mean "nothing happened", not
/// "mostly nothing happened".
//
// Field reads inside `#[test]` defs go through `tx_*` accessors, never
// inline, per the recorded `#[test]` + struct-field codegen hazard.

use init::shared {Shared}
use lib::types {Rope, Change, Selections}
use lib::rope {Rope.to_string, Rope.depth, Rope.bytes}
use lib::selection {Selections.primary_sel, Selections.cursor}
use lib::model {Document, Document.of_text}
use lib::history {History.undo, History.current_rope}
use lib::rope {Rope.of_string}
use lib::transaction {Transaction.apply, Transaction.validate, Rejection}
use lib::instances {}

// --- Accessors and builders ---

def tx_text (d : Document) : String := Rope.to_string d.rope

def tx_version (d : Document) : I64 := d.version

/// The caret a transaction came back with.
///
/// IT USED TO READ `d.selections`. Phase 8 moved the caret onto the editor state
/// (a document is shared by every view of it), so the transaction now TAKES the
/// selections and HANDS THEM BACK mapped -- `tx_cursor` reads the answer's second
/// half rather than a document field.
def tx_cursor (sel : Selections) : I64 :=
    match Selections.primary_sel sel {
        Option.some s => s.head,
        Option.none => 0 - 1
    }

/// One change, hand-built.
def tx_chg (a : I64) (b : I64) (t : String) : Change := { start := a, stop := b, text := t }

/// The applied document, or a marker naming the rejection -- so a failing
/// assertion reports WHICH rejection, not just false.
///
/// THE CARET GOES IN AT 0 and comes back unused: these cases are about the TEXT
/// a transaction produces, and the caret's own mapping has its own tests below.
def tx_applied (d : Document) (chs : List Change) : String :=
    match Transaction.apply d (Selections.cursor 0) chs {
        Result.ok grown =>
            match grown {
                Pair.pair next _ => "ok:" ++ Rope.to_string next.rope
            },
        Result.err why => "rejected:" ++ tx_rejection why
    }

/// The caret a transaction left, given the one it started from -- the mapping
/// half of the funnel, which the document can no longer carry.
def tx_cursor_after (d : Document) (start : Selections) (chs : List Change) : I64 :=
    match Transaction.apply d start chs {
        Result.ok grown =>
            match grown {
                Pair.pair _ sel => tx_cursor sel
            },
        Result.err _ => 0 - 2
    }

/// The rejection as a word, so the assertion output names the case.
def tx_rejection (r : Rejection) : String :=
    match r {
        Rejection.out_of_bounds _ => "out_of_bounds",
        Rejection.overlap _ _ => "overlap",
        Rejection.splits_char _ => "splits_char",
        Rejection.inverted _ _ => "inverted"
    }

// ── Applying: the happy path ──────────────────────────────────────────────

#[test]
def test_apply_insert : Bool :=
    String.beq (tx_applied (Document.of_text "ab") [tx_chg 1 1 "XY"]) "ok:aXYb"

#[test]
def test_apply_delete : Bool :=
    String.beq (tx_applied (Document.of_text "abcdef") [tx_chg 2 5 ""]) "ok:abf"

#[test]
def test_apply_replace : Bool :=
    String.beq (tx_applied (Document.of_text "hello world") [tx_chg 6 11 "ply"]) "ok:hello ply"

/// Several changes in ONE transaction: right-to-left application keeps
/// every offset valid, and the text agrees with a hand-built oracle.
/// Fixture: "abcdefghij", delete [8,10) "ij", insert [2,2) "XY":
/// -> "abXYcdefgh".
#[test]
def test_apply_multi : Bool :=
    let chs : List Change := [tx_chg 2 2 "XY", tx_chg 8 10 ""] in
    String.beq (tx_applied (Document.of_text "abcdefghij") chs) "ok:abXYcdefgh"

/// An empty change list is a legal transaction (no-op): applied, version
/// bumped, text unchanged. The bump is deliberate -- the edit SURFACE
/// moved even when the edit did not, and Phase 6/7's version checks
/// expect every applied transaction to move the number.
#[test]
def test_apply_empty_list : Bool :=
    match Transaction.apply (Document.of_text "abc") (Selections.cursor 0) List.empty {
        Result.ok grown =>
            match grown {
                Pair.pair d _ => tx_noop_check d
            },
        Result.err _ => false
    }

/// The no-op's two assertions, split so `d` is used once per def.
def tx_noop_check (d : Document) : Bool :=
    let shared := d in
    tx_noop_text shared && tx_noop_version shared

def tx_noop_text (d : Document) : Bool := String.beq (tx_text d) "abc"

def tx_noop_version (d : Document) : Bool := I64.beq (tx_version d) 1

// ── THE VERSION PIN ───────────────────────────────────────────────────────

/// One transaction: version 0 -> 1. Not 2, not 0 -- the single bump.
#[test]
def test_version_bumps_once : Bool :=
    match Transaction.apply (Document.of_text "abc") (Selections.cursor 0) [tx_chg 0 0 "x"] {
        Result.ok grown =>
            match grown {
                Pair.pair d _ => I64.beq (tx_version d) 1
            },
        Result.err _ => false
    }

/// Two transactions: 0 -> 1 -> 2, one bump each, the second's document
/// chained from the first.
#[test]
def test_version_bumps_per_transaction : Bool :=
    match Transaction.apply (Document.of_text "a") (Selections.cursor 0) [tx_chg 1 1 "b"] {
        Result.ok grown1 =>
            match grown1 {
                Pair.pair d1 sel1 =>
                    match Transaction.apply d1 sel1 [tx_chg 2 2 "c"] {
                        Result.ok grown2 =>
                            match grown2 {
                                Pair.pair d2 _ => I64.beq (tx_version d2) 2
                            },
                        Result.err _ => false
                    }
            },
        Result.err _ => false
    }

// ── Selections travel with the transaction ──────────────────────────────

/// A cursor AFTER an insert moves with the text: cursor at 3, insert
/// [1,1) "XY" -> cursor at 5. (The fixture's cursor starts somewhere other
/// than 0 -- a cursor at 0 is before the change and correctly stays.)
#[test]
def test_cursor_shifts : Bool :=
    let base : Document := Document.of_text "abc" in
    match Transaction.apply base (Selections.cursor 3) [tx_chg 1 1 "XY"] {
        Result.ok grown =>
            match grown {
                Pair.pair _ sel => I64.beq (tx_cursor sel) 5
            },
        Result.err _ => false
    }

/// A cursor BEFORE the insert stays put -- the other half of the rule.
#[test]
def test_cursor_before_stays : Bool :=
    let base : Document := Document.of_text "abc" in
    match Transaction.apply base (Selections.cursor 0) [tx_chg 1 1 "XY"] {
        Result.ok grown =>
            match grown {
                Pair.pair _ sel => I64.beq (tx_cursor sel) 0
            },
        Result.err _ => false
    }

/// A cursor inside a deleted range collapses to the range's start -- the
/// same rule `selection_tests` pins, exercised through the funnel. The
/// fixture's cursor starts at 4, INSIDE [2,5).
#[test]
def test_cursor_collapses_in_delete : Bool :=
    let base : Document := Document.of_text "abcdefgh" in
    match Transaction.apply base (Selections.cursor 4) [tx_chg 2 5 ""] {
        Result.ok grown =>
            match grown {
                Pair.pair _ sel => I64.beq (tx_cursor sel) 2
            },
        Result.err _ => false
    }

// ── Rejections: the document is untouched ───────────────────────────────

/// An offset past the end is rejected and the document keeps its text
/// AND its version -- "nothing happened".
#[test]
def test_reject_out_of_bounds : Bool :=
    match Transaction.apply (Document.of_text "abc") (Selections.cursor 0) [tx_chg 9 12 "x"] {
        Result.err _ => tx_untouched,
        Result.ok _ => false
    }

/// "Untouched" is a constant: the document a rejection must equal.
def tx_untouched : Bool := String.beq (tx_text (Document.of_text "abc")) "abc"

/// A negative offset is rejected.
#[test]
def test_reject_negative : Bool :=
    let doc : Document := Document.of_text "abc" in
    match Transaction.apply doc (Selections.cursor 0) [tx_chg (0 - 1) 1 "x"] {
        Result.err _ => true,
        Result.ok _ => false
    }

/// An inverted change (`stop < start`) is rejected by the bounds check.
#[test]
def test_reject_inverted : Bool :=
    match Transaction.apply (Document.of_text "abc") (Selections.cursor 0) [tx_chg 2 1 "x"] {
        Result.err _ => true,
        Result.ok _ => false
    }

/// Unsorted changes are rejected: the second starts before the first ends.
#[test]
def test_reject_unsorted : Bool :=
    let chs : List Change := [tx_chg 4 6 "x", tx_chg 1 2 "y"] in
    match Transaction.apply (Document.of_text "0123456789") (Selections.cursor 0) chs {
        Result.err _ => true,
        Result.ok _ => false
    }

/// Overlapping changes are rejected: [2,6) and [5,8) share a byte.
#[test]
def test_reject_overlap : Bool :=
    let chs : List Change := [tx_chg 2 6 "x", tx_chg 5 8 "y"] in
    match Transaction.apply (Document.of_text "0123456789") (Selections.cursor 0) chs {
        Result.err _ => true,
        Result.ok _ => false
    }

/// An adjacent pair is LEGAL: [2,6) then [6,8) touch but do not overlap,
/// because the ranges are half-open. Pinned so the overlap check cannot
/// grow an off-by-one and reject the touching case editors rely on.
#[test]
def test_adjacent_is_legal : Bool :=
    let chs : List Change := [tx_chg 2 6 "x", tx_chg 6 8 "y"] in
    match Transaction.apply (Document.of_text "0123456789") (Selections.cursor 0) chs {
        Result.ok grown =>
            match grown {
                Pair.pair d _ => String.beq (tx_text d) "01xy89"
            },
        Result.err _ => false
    }

/// THE UTF-8 PIN (the plan's named risk): an offset inside a multi-byte
/// sequence is REJECTED rather than producing invalid text. Fixture
/// "café": the `é` is bytes [3,5), so offset 4 is a continuation byte.
#[test]
def test_reject_splits_char : Bool :=
    match Transaction.apply (Document.of_text "café") (Selections.cursor 0) [tx_chg 4 4 "x"] {
        Result.err _ => tx_untouched_cafe,
        Result.ok _ => false
    }

/// "Untouched" for the UTF-8 fixture.
def tx_untouched_cafe : Bool := String.beq (tx_text (Document.of_text "café")) "café"

/// The legal boundary next to it is accepted: offset 5 is the character
/// after `é`, an ordinary ASCII boundary.
#[test]
def test_accepts_char_boundary : Bool :=
    match Transaction.apply (Document.of_text "café") (Selections.cursor 0) [tx_chg 5 5 "!"] {
        Result.ok grown =>
            match grown {
                Pair.pair d _ => String.beq (tx_text d) "café!"
            },
        Result.err _ => false
    }

/// A change list where only the LAST change is bad is rejected whole --
/// validation is all-or-nothing, so no half-applied edit list exists.
#[test]
def test_reject_is_whole_list : Bool :=
    let chs : List Change := [tx_chg 0 0 "good", tx_chg 99 99 "bad"] in
    match Transaction.apply (Document.of_text "abc") (Selections.cursor 0) chs {
        Result.err _ => true,
        Result.ok _ => false
    }

// ── validate directly ────────────────────────────────────────────────────

#[test]
def test_validate_ok : Bool :=
    match Transaction.validate (Rope.of_string "abc") [tx_chg 0 0 "x"] {
        Result.ok _ => true,
        Result.err _ => false
    }

#[test]
def test_validate_empty_list : Bool :=
    match Transaction.validate (Rope.of_string "abc") List.empty {
        Result.ok _ => true,
        Result.err _ => false
    }

// ── bytes and undo integration ───────────────────────────────────────────

/// A transaction on a CHUNKED document (over the 1 KiB target) applies
/// correctly -- the funnel's rope walk, not the single-leaf case.
#[test]
def test_apply_on_chunked : Bool :=
    let doc : Document := Document.of_text (tx_repeat "ab" 800) in
    match Transaction.apply doc (Selections.cursor 0) [tx_chg 900 1100 "XY"] {
        Result.ok grown =>
            match grown {
                Pair.pair d _ =>
                    let want : String := tx_flat_replace (tx_repeat "ab" 800) 900 1100 "XY" in
                    String.beq (tx_text d) want
            },
        Result.err _ => false
    }

/// Undo after a transaction returns the pre-transaction rope: the
/// document's history was committed by the funnel, so `History.undo`
/// works on `d.history` exactly as it does on a bare history.
#[test]
def test_undo_through_the_funnel : Bool :=
    match Transaction.apply (Document.of_text "abc") (Selections.cursor 0) [tx_chg 3 3 "def"] {
        Result.ok grown =>
            match grown {
                Pair.pair d _ =>
                    match History.undo d.history {
                        Option.some back =>
                            let rope : Rope := History.current_rope back in
                            String.beq (Rope.to_string rope) "abc",
                        Option.none => false
                    }
            },
        Result.err _ => false
    }

// --- helpers ---

#[terminating]
def tx_repeat (s : String) (n : I64) : String :=
    if I64.beq n 0 then "" else String.concat s (tx_repeat s (n - 1))

// --- THE SHAPE PIN: typing at EOF must not leave a skewed rope ---
//
// `Rope.replace` splits and concatenates WITHOUT rebalancing, and a split at
// either END of a document is degenerate: `Rope.split_at r b` answers
// `(r, leaf "")` and `Rope.split_at r 0` answers `(leaf "", r)`, so appending at
// end-of-document -- which is what typing is -- wraps the tree in TWO fresh
// levels per keystroke. `transaction.mo` now rebalances once per applied
// transaction, and these three cases pin that.
//
// WHAT IT COST BEFORE: 300 characters typed at EOF left a rope ~600 levels deep
// over ~2 leaves. Every `line_of`, `line_start` and row `slice` walked all of
// them (with a `Rope.bytes` read apiece), and every `split_at` allocated the
// whole path -- the editor getting slower the longer you type, which is the one
// performance property a text editor must not have.

/// The document after `n` single-character appends at the end of its text.
///
/// `d` RIDES ONE BARE ALIAS: the loop reads its rope, hands the document to
/// `Transaction.apply`, and recurses on what comes back -- three mentions of an
/// affine value, which the rule refuses unless the reads are the same `let`. The
/// alias is the remedy `view.mo` uses for one `Document` read twice; `Shared.of`
/// would allocate a cell per keystroke, which is the cost this very test is
/// about.
#[terminating]
def tx_type_at_end (d : Document) (sel : Selections) (n : I64) : Document :=
    if Bool.not (0 < n)
    then d
    else
        let doc := d in
        let caret := sel in
        let at : I64 := Rope.bytes (tx_doc_rope doc) in
        match Transaction.apply doc caret [tx_chg at at "x"] {
            Result.err _ => doc,
            Result.ok grown =>
                match grown {
                    Pair.pair next _ => tx_type_at_end next caret (n - 1)
                }
        }

/// The rope of a document, read once.
def tx_doc_rope (d : Document) : Rope := match d { { rope, .. } => rope }

/// THE PIN: after 300 EOF keystrokes the rope is still SHALLOW.
///
/// The bound is deliberately loose -- `Rope.depth_limit` for a handful of leaves
/// is single digits -- so the test asserts the PROPERTY (depth stays logarithmic
/// rather than linear in the keystroke count) and not an exact shape. Without the
/// `Rope.balance` call in `Transaction.apply_fields` this measures ~600.
#[test]
def test_typing_at_end_keeps_the_rope_shallow : Bool :=
    let start : Document := Document.of_text "abc" in
    let typed : Document := tx_type_at_end start (Selections.cursor 3) 300 in
    Rope.depth (tx_doc_rope typed) < 40

/// And the text is still exactly right: 300 `x`s after `abc`.
#[test]
def test_typing_at_end_keeps_the_text : Bool :=
    let start : Document := Document.of_text "abc" in
    let typed : Document := tx_type_at_end start (Selections.cursor 3) 300 in
    String.beq (tx_text typed) (String.concat "abc" (tx_repeat "x" 300))

/// THE INTERIOR CASE, so the fix is not only about EOF: 200 edits in the MIDDLE
/// of a long line are equally degenerate (`split_at` on both sides of the caret)
/// and must also stay shallow.
#[test]
def test_typing_in_the_middle_keeps_the_rope_shallow : Bool :=
    let start : Document := Document.of_text (tx_repeat "abcdefghij\n" 500) in
    let typed : Document := tx_mid_edits start (Selections.cursor 0) 200 in
    Rope.depth (tx_doc_rope typed) < 60

/// `n` single-character inserts at offset 5.
#[terminating]
def tx_mid_edits (d : Document) (sel : Selections) (n : I64) : Document :=
    if Bool.not (0 < n)
    then d
    else
        let doc := d in
        match Transaction.apply doc sel [tx_chg 5 5 "y"] {
            Result.err _ => doc,
            Result.ok grown =>
                match grown {
                    Pair.pair next _ => tx_mid_edits next (Selections.cursor 6) (n - 1)
                }
        }

/// The flat oracle (the same one `rope_tests` uses).
def tx_flat_replace (s : String) (start : I64) (stop : I64) (text : String) : String :=
    String.concat (String.slice s 0 start) (String.concat text (String.drop stop s))
