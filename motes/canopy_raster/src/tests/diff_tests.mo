/// Keyed reconciliation and damage merging, on display lists built by hand.
///
/// `canopy_raster/src/diff.mo`'s two questions are pure functions of
/// `List Drawn`, so both are tested here without a canvas, a window or a font.
/// Every expectation is a rect computed from the two frames the test constructs,
/// so a failure names the rule that broke rather than a number that drifted.
///
/// The cases are the ones a real frame produces:
///
///   * an unchanged frame damages nothing (the whole point of the module);
///   * a changed label damages its own rect and no other;
///   * an element that appears or disappears damages the rect it occupied;
///   * an INSERTION does not damage the entries below it that did not move --
///     the case a positional diff gets wrong, and the reason this is keyed on
///     `(bounds, primitive)` rather than on index.
use canopy {Drawn, FontId, Primitive}
use canopy_layout {Point, Rect}
use canopy_paint {Color}
use lib::diff {diff, merge, touch, union}

// ─── building blocks ─────────────────────────────────────────────────

/// A rect at `(x, y)`, `w` x `h`.
def box (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

/// Black, for anything whose colour does not matter.
def black : Color := Color.rgb 0i64 0i64 0i64

/// Red, for "this one changed".
def red : Color := Color.rgb 255i64 0i64 0i64

/// A `Drawn` holding a black fill at `r`.
def fill_at (r : Rect) : Drawn :=
    fill_at_c r black

/// A `Drawn` holding a fill of `c` at `r`.
def fill_at_c (r : Rect) (c : Color) : Drawn :=
    let d : Drawn := { bounds := r, prim := Primitive.fill_rect r 0.0 c } in d

/// A `Drawn` holding a text run at `r`.
def text_at (r : Rect) (s : String) : Drawn :=
    let origin : Point := { x := r.x, y := r.y } in
    let p : Primitive := Primitive.text_run origin (FontId.of_id 0i64) 16.0 s black in
    let d : Drawn := { bounds := r, prim := p } in d

/// A `Drawn` holding a text run at `r`, carrying `k` as its element's key.
def keyed_text_at (k : String) (r : Rect) (s : String) : Drawn :=
    let origin : Point := { x := r.x, y := r.y } in
    let p : Primitive := Primitive.text_run origin (FontId.of_id 0i64) 16.0 s black in
    let d : Drawn := { bounds := r, prim := p, key := k } in d

/// A one-entry list.
def one (d : Drawn) : List Drawn := List.cons d List.empty

/// A two-entry list.
def two (a : Drawn) (b : Drawn) : List Drawn := List.cons a (List.cons b List.empty)

/// The rects in `rs` as a list of four numbers, for a readable failure.
#[terminating]
def count (rs : List Rect) : I64 :=
    match rs {
        List.empty => 0i64,
        List.cons _ rest => I64.add 1i64 (count rest),
    }

/// The first rect, or a sentinel.
#[partial]
def head_rect (rs : List Rect) : Rect :=
    match rs {
        List.cons r _ => r,
        List.empty => box (-9999.0) (-9999.0) 0.0 0.0,
    }

/// Whether two rects are the same, edge for edge.
def eq_rect (a : Rect) (b : Rect) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y && F64.beq a.width b.width && F64.beq a.height b.height

// ─── the diff ────────────────────────────────────────────────────────

#[test]
def test_an_unchanged_frame_damages_nothing : Bool :=
    // The whole point: a frame that is identical to the last one uploads nothing.
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at (box 20.0 0.0 10.0 10.0) in
    I64.beq (count (diff (two a b) (two a b))) 0i64

#[test]
def test_a_changed_colour_damages_its_own_rect_once : Bool :=
    // Same bounds, different fill: the entry moved nowhere and still needs
    // repainting. A bounds-only diff would miss this -- which is why `same_entry`
    // compares the primitive too. ONE rect, not two: both sides of the change
    // occupy the same region, and uploading it twice is work for nothing. The
    // dedupe is what makes this one.
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at_c (box 0.0 0.0 10.0 10.0) red in
    let rs : List Rect := diff (one a) (one b) in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) (box 0.0 0.0 10.0 10.0)

#[test]
def test_a_changed_label_damages_its_rect : Bool :=
    // The case a button's count makes: the rect is fixed, the text is not.
    let a : Drawn := text_at (box 0.0 0.0 40.0 20.0) "1" in
    let b : Drawn := text_at (box 0.0 0.0 40.0 20.0) "2" in
    I64.beq (count (diff (one a) (one b))) 1i64

#[test]
def test_a_moved_element_damages_both_rects : Bool :=
    // Its old rect must be repainted to erase it, and its new one to draw it. Two
    // rects, not one.
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at (box 50.0 0.0 10.0 10.0) in
    let rs : List Rect := diff (one a) (one b) in
    I64.beq (count rs) 2i64
        && eq_rect (head_rect rs) (box 50.0 0.0 10.0 10.0)

#[test]
def test_an_appearing_element_damages_its_rect : Bool :=
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at (box 20.0 0.0 10.0 10.0) in
    let rs : List Rect := diff (one a) (two a b) in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) (box 20.0 0.0 10.0 10.0)

#[test]
def test_a_vanishing_element_damages_its_old_rect : Bool :=
    // Erasure is the direction a caller must not skip: nothing in the new frame
    // mentions this rect, and leaving it unpainted leaves the old pixels visible.
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at (box 20.0 0.0 10.0 10.0) in
    let rs : List Rect := diff (two a b) (one b) in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) (box 0.0 0.0 10.0 10.0)

#[test]
def test_an_insertion_leaves_the_unchanged_entries_alone : Bool :=
    // THE keyed case. `b` and `c` are identical in both frames; only the inserted
    // `a` damages anything. A positional diff would report `b` and `c` as changed
    // because their indices shifted, and upload the whole frame.
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at (box 20.0 0.0 10.0 10.0) in
    let c : Drawn := fill_at (box 40.0 0.0 10.0 10.0) in
    let before : List Drawn := two b c in
    let after : List Drawn := List.cons a (two b c) in
    let rs : List Rect := diff before after in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) (box 0.0 0.0 10.0 10.0)

#[test]
def test_a_reordered_frame_damages_nothing : Bool :=
    // Two entries swapped: both are present, neither changed, so nothing needs
    // repainting. Order is not a visual property.
    let a : Drawn := fill_at (box 0.0 0.0 10.0 10.0) in
    let b : Drawn := fill_at (box 20.0 0.0 10.0 10.0) in
    I64.beq (count (diff (two a b) (two b a))) 0i64

#[test]
def test_an_empty_pair_damages_nothing : Bool :=
    I64.beq (count (diff List.empty List.empty)) 0i64

// ─── keys ────────────────────────────────────────────────────────────

#[test]
def test_a_keyed_entry_that_keeps_its_key_and_drawing_is_unchanged : Bool :=
    // The identity half: same key, same rect, same text. Nothing to repaint.
    let a : Drawn := keyed_text_at "q" (box 0.0 0.0 40.0 20.0) "hi" in
    let b : Drawn := keyed_text_at "q" (box 0.0 0.0 40.0 20.0) "hi" in
    I64.beq (count (diff (one a) (one b))) 0i64

#[test]
def test_a_key_change_at_the_same_rect_repaints : Bool :=
    // Two DIFFERENT widgets that happen to draw the same glyphs in the same
    // place: not interchangeable, so the rect is repainted. This is the case a
    // keyless diff cannot see at all -- and it is the reason keys are compared
    // rather than only geometry.
    let a : Drawn := keyed_text_at "q" (box 0.0 0.0 40.0 20.0) "hi" in
    let b : Drawn := keyed_text_at "r" (box 0.0 0.0 40.0 20.0) "hi" in
    I64.beq (count (diff (one a) (one b))) 1i64

#[test]
def test_a_keyed_entry_matches_a_renamed_copy_of_itself_elsewhere : Bool :=
    // Moved: both rects. The key is what makes this "the same widget, moved"
    // rather than "one vanished and one appeared", which matters for the widget
    // state a shell carries across frames -- the RECTS are the same answer
    // either way.
    let a : Drawn := keyed_text_at "row-3" (box 0.0 0.0 40.0 20.0) "hi" in
    let b : Drawn := keyed_text_at "row-3" (box 0.0 40.0 40.0 20.0) "hi" in
    let rs : List Rect := diff (one a) (one b) in
    I64.beq (count rs) 2i64

#[test]
def test_an_insertion_of_a_keyed_sibling_spares_the_others : Bool :=
    // THE case the phase exists for. `b` and `c` are keyed and unchanged; the
    // inserted `a` is the only damage, even though every index below it shifted.
    let a : Drawn := keyed_text_at "a" (box 0.0 0.0 40.0 20.0) "one" in
    let b : Drawn := keyed_text_at "b" (box 0.0 20.0 40.0 20.0) "two" in
    let c : Drawn := keyed_text_at "c" (box 0.0 40.0 40.0 20.0) "three" in
    let before : List Drawn := two b c in
    let after : List Drawn := List.cons a (two b c) in
    let rs : List Rect := diff before after in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) (box 0.0 0.0 40.0 20.0)

#[test]
def test_an_anonymous_entry_never_matches_a_keyed_one : Bool :=
    // A keyed entry and an anonymous one drawing the same thing are not the same
    // widget: the anonymous one has no identity to offer, and matching it against
    // a named one would let a name be silently dropped. One rect -- the same
    // region, deduplicated.
    let a : Drawn := text_at (box 0.0 0.0 40.0 20.0) "hi" in
    let b : Drawn := keyed_text_at "q" (box 0.0 0.0 40.0 20.0) "hi" in
    I64.beq (count (diff (one a) (one b))) 1i64

// ─── merging ─────────────────────────────────────────────────────────

#[test]
def test_merging_two_overlapping_rects_yields_one : Bool :=
    let a : Rect := box 0.0 0.0 20.0 20.0 in
    let b : Rect := box 10.0 10.0 20.0 20.0 in
    let rs : List Rect := merge (two_rects a b) in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) (box 0.0 0.0 30.0 30.0)

#[test]
def test_merging_two_disjoint_rects_keeps_both : Bool :=
    // A merge that collapsed disjoint rects would repaint everything between them.
    let a : Rect := box 0.0 0.0 10.0 10.0 in
    let b : Rect := box 100.0 100.0 10.0 10.0 in
    I64.beq (count (merge (two_rects a b))) 2i64

#[test]
def test_touching_rects_merge : Bool :=
    // Sharing an edge counts: the union is free and saves an upload.
    let a : Rect := box 0.0 0.0 10.0 10.0 in
    let b : Rect := box 10.0 0.0 10.0 10.0 in
    touch a b && I64.beq (count (merge (two_rects a b))) 1i64

#[test]
def test_a_gap_of_one_unit_keeps_two_rects : Bool :=
    // The boundary the previous test pins from the other side.
    let a : Rect := box 0.0 0.0 10.0 10.0 in
    let b : Rect := box 11.0 0.0 10.0 10.0 in
    Bool.not (touch a b) && I64.beq (count (merge (two_rects a b))) 2i64

#[test]
def test_union_covers_both : Bool :=
    let a : Rect := box 5.0 5.0 10.0 10.0 in
    let b : Rect := box 0.0 0.0 4.0 30.0 in
    eq_rect (union a b) (box 0.0 0.0 15.0 30.0)

#[test]
def test_a_single_rect_merges_to_itself : Bool :=
    let a : Rect := box 3.0 4.0 5.0 6.0 in
    let rs : List Rect := merge (List.cons a List.empty) in
    I64.beq (count rs) 1i64 && eq_rect (head_rect rs) a

/// A two-element rect list.
def two_rects (a : Rect) (b : Rect) : List Rect :=
    List.cons a (List.cons b List.empty)
