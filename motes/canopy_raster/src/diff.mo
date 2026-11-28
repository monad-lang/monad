/// Keyed reconciliation: diff two frames, and report only what moved.
///
/// `plans/library-ideas/canopy.md` Phase 2 deferred "keyed reconciliation for the
/// damage diff" to here. What Phase 4 shipped is `damage_rects`, which answers
/// "which rects does this frame touch" -- correct, and useless for finding out
/// what CHANGED, because it says the same thing about frame N and frame N+1.
///
/// This module is the other half: given two display lists, answer the rects where
/// they differ. A shell then uploads only those, which is the whole point of
/// damage -- the plan's measured constraint is that a damage rect bounds
/// per-frame work.
///
/// ## Why "keyed"
///
/// A naive diff compares entry i of the old list with entry i of the new one. That
/// is wrong the moment an element is inserted: inserting a row at the top shifts
/// every later index by one, so a naive diff reports the whole list as changed and
/// uploads everything. The classic fix is to give each entry a stable KEY and
/// match old to new by key rather than by position.
///
/// Phase 6 gave `canopy::Element` a real key (`Element.key`, carried onto every
/// `Drawn`), so the rule now matches old to new by identity AND geometry:
///
///   * two KEYED entries match when their keys, rects and primitives agree;
///   * two anonymous entries match when their rects and primitives agree;
///   * "present in both, unchanged" contributes nothing -- which is the win.
///
/// The reconciliation itself lives in `canopy::render` (`damage`/`same_drawn`),
/// because `Drawn` and `Element` live there and `canopy` must not depend on a
/// rasterizer. This module keeps the part that is the rasterizer's own: merging
/// the rects into fewer uploads, and comparing primitives so `damage_rects` can
/// tell "the same drawing" from "a different one".
///
/// ## The two answers
///
/// `diff` returns the rects to repaint, which is the union of:
///
///   * every entry in the new list that is not in the old one (appeared or moved);
///   * every entry in the old list that is not in the new one (disappeared, so its
///     old rect needs repainting to erase it).
use canopy::render {
    Drawn, Drawn.bounds, Drawn.prim, Drawn.key, Drawn.is_keyed, damage, same_drawn,
}
use canopy::types {FontId, Primitive}
use canopy_layout {Point, Rect}
use canopy_paint {Color, PathCmd}

/// The rects where `old` and `new` differ.
///
/// Order is "old-only rects, then new-only rects", so a caller that stops early
/// still repaints the erasures -- the visually wrong direction to omit. The
/// rects are deduplicated, so an entry that changed in place appears once.
///
/// This is `canopy::render`'s `damage`, re-exported rather than reimplemented.
/// Phase 2 wrote a keyless copy here because `canopy::Element` had no key to
/// reconcile on; Phase 6 gave `Drawn` one (`Element.key`), and a second
/// implementation of the same rule is a second place for it to drift. A shell
/// that has a display list should call this; the module's remaining job is the
/// merging and the primitive comparison that the rasterizer's own damage list
/// needs.
pub def diff (old : List Drawn) (new : List Drawn) : List Rect := damage old new

/// Whether two display-list entries are the same drawing in the same place.
///
/// Delegates to `canopy::render`'s `same_drawn`, which also compares the KEY --
/// "the widget called `q`" and "the widget called `r`" are different widgets even
/// when they draw the same glyphs at the same place.
pub def same_entry (a : Drawn) (b : Drawn) : Bool := same_drawn a b

/// Whether two rects are the same, edge for edge.
///
/// `Rect` has no `BEq` -- `canopy_layout` is deliberately instance-free so it can
/// be a leaf -- so every comparison in this module is spelled out. The tolerance is
/// exact: two rects a sub-pixel apart ARE different, and treating them as equal
/// would leave a one-pixel seam.
def same_rect (a : Rect) (b : Rect) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y && F64.beq a.width b.width && F64.beq a.height b.height

/// Whether two primitives draw the same thing.
///
/// Every arm compared field for field. A `Primitive` is a flat drawing
/// instruction, so "the same" is exactly "the same fields" -- there is no shared
/// state, no id and no handle to be equal-but-different.
#[partial]
pub def same_prim (a : Primitive) (b : Primitive) : Bool :=
    same_prim_sh (Shared.of a) (Shared.of b)

/// `same_prim` with both primitives as handles.
///
/// Every arm is a ONE-sided match over `a` that dispatches to a helper matching `b`
/// the same way. The self-hosted codegen cannot eliminate a constructor whose arm
/// binds more fields than the matcher's minor has lambdas ("elim minor has fewer
/// lambdas than its constructor has fields"), so destructuring BOTH sides in one
/// `match` trips it on a six-field constructor like `text_run`. Two one-sided
/// matches per comparison is the shape it compiles.
#[partial]
def same_prim_sh (a : Shared Primitive) (b : Shared Primitive) : Bool :=
    match Shared.get a {
        Primitive.fill_rect ar arad ac => same_fill (Shared.get b) ar arad ac,
        Primitive.stroke_rect ar arad aw ac => same_stroke (Shared.get b) ar arad aw ac,
        Primitive.fill_path acmds ac => same_fill_path (Shared.get b) acmds ac,
        Primitive.text_run ao af apx atxt ac => same_text (Shared.get b) ao af apx atxt ac,
        Primitive.image ar ahandle => same_image (Shared.get b) ar ahandle,
        Primitive.push_clip ar => same_push (Shared.get b) ar,
        Primitive.pop_clip => same_pop (Shared.get b),
        Primitive.translate adx ady abody => same_translate (Shared.get b) adx ady abody,
    }

/// `same_prim`'s `fill_rect` arm.
#[partial]
def same_fill (b : Primitive) (r : Rect) (radius : F64) (c : Color) : Bool :=
    match b {
        Primitive.fill_rect br brad bc => same_rect r br && F64.beq radius brad && same_color c bc,
        _ => false,
    }

/// `same_prim`'s `stroke_rect` arm.
#[partial]
def same_stroke (b : Primitive) (r : Rect) (radius : F64) (w : F64) (c : Color) : Bool :=
    match b {
        Primitive.stroke_rect br brad bw bc =>
            same_rect r br && F64.beq radius brad && F64.beq w bw && same_color c bc,
        _ => false,
    }

/// `same_prim`'s `fill_path` arm.
#[partial]
def same_fill_path (b : Primitive) (cmds : List PathCmd) (c : Color) : Bool :=
    match b {
        Primitive.fill_path bcmds bc => same_cmds cmds bcmds && same_color c bc,
        _ => false,
    }

/// `same_prim`'s `text_run` arm.
#[partial]
def same_text (b : Primitive) (o : Point) (f : FontId) (px : F64) (t : String) (c : Color) : Bool :=
    match b {
        Primitive.text_run bo bf bpx bt bc =>
            same_point o bo && I64.beq (FontId.id_of f) (FontId.id_of bf)
                && F64.beq px bpx && String.beq t bt && same_color c bc,
        _ => false,
    }

/// `same_prim`'s `image` arm.
#[partial]
def same_image (b : Primitive) (r : Rect) (handle : I64) : Bool :=
    match b {
        Primitive.image br bhandle => same_rect r br && I64.beq handle bhandle,
        _ => false,
    }

/// `same_prim`'s `push_clip` arm.
#[partial]
def same_push (b : Primitive) (r : Rect) : Bool :=
    match b {
        Primitive.push_clip br => same_rect r br,
        _ => false,
    }

/// `same_prim`'s `pop_clip` arm.
#[partial]
def same_pop (b : Primitive) : Bool :=
    match b {
        Primitive.pop_clip => true,
        _ => false,
    }

/// `same_prim`'s `translate` arm.
///
/// The `body` is compared too: a translate with a different body draws a different
/// thing even at the same offset.
#[terminating]
def same_translate (b : Primitive) (dx : F64) (dy : F64) (body : List Primitive) : Bool :=
    match b {
        Primitive.translate bdx bdy bbody => F64.beq dx bdx && F64.beq dy bdy && same_prims body bbody,
        _ => false,
    }

/// Whether two primitive lists draw the same thing, entry for entry.
#[terminating]
def same_prims (as_ : List Primitive) (bs : List Primitive) : Bool :=
    match as_ {
        List.empty =>
            match bs {
                List.empty => true,
                List.cons _ _ => false,
            },
        List.cons ahd atl =>
            match bs {
                List.empty => false,
                List.cons bhd btl => same_prim ahd bhd && same_prims atl btl,
            },
    }

/// Whether two path command lists are the same.
#[terminating]
def same_cmds (as_ : List PathCmd) (bs : List PathCmd) : Bool :=
    match as_ {
        List.empty =>
            match bs {
                List.empty => true,
                List.cons _ _ => false,
            },
        List.cons ahd atl =>
            match bs {
                List.empty => false,
                List.cons bhd btl => same_cmd ahd bhd && same_cmds atl btl,
            },
    }

/// Whether two path commands are the same.
pub def same_cmd (a : PathCmd) (b : PathCmd) : Bool :=
    match a {
        PathCmd.move_to ap =>
            match b {
                PathCmd.move_to bp => same_point ap bp,
                _ => false,
            },
        PathCmd.line_to ap =>
            match b {
                PathCmd.line_to bp => same_point ap bp,
                _ => false,
            },
        PathCmd.quad_to ac ap =>
            match b {
                PathCmd.quad_to bc bp => same_point ac bc && same_point ap bp,
                _ => false,
            },
        PathCmd.cubic_to ac1 ac2 ap =>
            match b {
                PathCmd.cubic_to bc1 bc2 bp =>
                    same_point ac1 bc1 && same_point ac2 bc2 && same_point ap bp,
                _ => false,
            },
        PathCmd.close => match b { PathCmd.close => true, _ => false },
    }

/// Whether two points are the same.
pub def same_point (a : Point) (b : Point) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y

/// Whether two colours are the same, channel for channel.
pub def same_color (a : Color) (b : Color) : Bool :=
    F64.beq a.r b.r && F64.beq a.g b.g && F64.beq a.b b.b && F64.beq a.a b.a

/// Merge overlapping damage rects into fewer, larger ones.
///
/// A frame where a label changed in three places produces three rects, and three
/// texture uploads. One upload covering all three is usually cheaper -- the
/// plan's measured constraint is uploads and per-pixel work, and a merged rect
/// trades some extra pixels for one fewer call.
///
/// The merge is a single pass: take a rect, absorb every later rect it touches or
/// overlaps, and recurse on the rest. Absorbing an overlapping rect can make the
/// result overlap a rect that was skipped before, so this is not a minimal cover --
/// it is a cheap, deterministic reduction. `merge_twice` runs it again so the
/// widened rects get one more chance, which is the standard fixpoint and enough
/// for the shapes a frame produces.
pub def merge (rs : List Rect) : List Rect :=
    once_pass (once_pass rs)

/// Two reduction passes, which is enough for the shapes a frame produces:
/// absorbing one rect grows it, and the second pass gives the grown rect a chance
/// to absorb a neighbour the first pass had already skipped.
def merge_twice (rs : List Rect) : List Rect :=
    once_pass (once_pass rs)

/// `r` grown to cover every rect in `xs` it touches; the leftovers, reversed.
#[terminating]
def absorb (r : Rect) (xs : List Rect) (left : List Rect) : Pair Rect (List Rect) :=
    match xs {
        List.empty => Pair.pair r left,
        List.cons x rest =>
            if touch r x
            then absorb (union r x) rest left
            else absorb r rest (List.cons x left),
    }

/// One full reduction: every rect absorbed into its first toucher.
#[terminating]
def once_pass (rs : List Rect) : List Rect :=
    match rs {
        List.empty => List.empty,
        List.cons r rest =>
            let got : Pair Rect (List Rect) := absorb r rest List.empty in
            match got {
                Pair.pair merged leftovers =>
                    List.cons merged (once_pass (reverse_rects leftovers List.empty)),
            },
    }

/// `reverse` with an accumulator.
#[terminating]
def reverse_rects (xs : List Rect) (acc : List Rect) : List Rect :=
    match xs {
        List.empty => acc,
        List.cons x rest => reverse_rects rest (List.cons x acc),
    }

/// Whether two rects touch or overlap, edges included.
///
/// Edges included on purpose: two rects sharing an edge are adjacent, and a
/// repaint that draws one but not the other leaves the shared row correct -- but
/// merging them is free and saves a call.
pub def touch (a : Rect) (b : Rect) : Bool :=
    Bool.not (separated a b)

/// Whether `a` and `b` are disjoint with a gap.
def separated (a : Rect) (b : Rect) : Bool :=
    (a.x + a.width) < b.x || (b.x + b.width) < a.x
        || (a.y + a.height) < b.y || (b.y + b.height) < a.y

/// The smallest rect covering both.
pub def union (a : Rect) (b : Rect) : Rect :=
    let x : F64 := min2 a.x b.x in
    let y : F64 := min2 a.y b.y in
    let right : F64 := max2 (a.x + a.width) (b.x + b.width) in
    let bottom : F64 := max2 (a.y + a.height) (b.y + b.height) in
    let r : Rect := { x := x, y := y, width := right - x, height := bottom - y } in r

/// The smaller of two numbers.
def min2 (a : F64) (b : F64) : F64 :=
    if a < b then a else b

/// The larger of two numbers.
def max2 (a : F64) (b : F64) : F64 :=
    if b < a then a else b
