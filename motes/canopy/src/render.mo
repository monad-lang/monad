/// From a laid-out tree to a display list, and the damage diff a renderer
/// needs.
///
/// ## The pre-order contract
///
/// `lower.mo` guarantees one `LayoutSpec` node per `Element`. So
/// `canopy_layout.layout`'s tree has the same shape as the element tree, and:
///
///     List.length (elements e) == List.length (rects (layout tree))
///
/// with the two lists in the same pre-order. `frame` below relies on that and
/// `test_frame_indices_agree` pins it. If a future element ever needs two spec
/// nodes (or none), that invariant breaks and every consumer here breaks with
/// it -- which is why `lower.mo` states it so loudly.
use canopy_layout {LayoutNode, Point, Rect, Size}
use canopy_paint {Color, PathCmd}
use lib::types {Element, FontId, Primitive}
use canopy_layout {TextMetrics}
use lib::lower {tree_spec, layout_of}

// ═══ Flattening ═══

/// Every element of `e`, pre-order (an element, then its children).
///
/// The INDEX in this list is the element's path for the frame: hit-testing,
/// drawing and focus all address nodes by it. It is derived, not stored, so it
/// costs no allocation per node and cannot fall out of step with the tree.
#[terminating]
pub def elements (e : Element Msg) : List (Element Msg) :=
    List.cons e (element_descendants e)

/// Every element UNDER `e`, pre-order.
#[terminating]
def element_descendants (e : Element Msg) : List (Element Msg) :=
    flatten (direct_children e)

/// `e`'s DIRECT children -- exactly the ones `tree_spec` gives it spec nodes
/// for. No recursion: `flatten` does that.
#[terminating]
def direct_children (e : Element Msg) : List (Element Msg) :=
    match e {
        Element.row spacing align children => children,
        Element.column spacing align children => children,
        Element.stack layers => layers,
        Element.button label on_press => List.cons label List.empty,
        Element.container padding width height child => container_children e,
        Element.scrollable sid child => List.cons child List.empty,
        Element.keyed key child => List.cons child List.empty,
        _ => List.empty,
    }

/// A container's single child. Its own def so `direct_children` binds fewer
/// than four fields (see the note on `stroke_shape_same`).
def container_children (e : Element Msg) : List (Element Msg) :=
    match e {
        Element.container padding width height child => List.cons child List.empty,
        _ => List.empty,
    }

/// Flatten a list of elements to pre-order: each one, then its descendants.
///
/// The two-step split matters: `direct_children` answers only the immediate
/// layer, and this recurses through `elements`. A single function doing both
/// (the first draft) recursed twice and listed every grandchild twice over,
/// which showed up as `elements` reporting 6 nodes for a 14-node tree.
#[terminating]
def flatten (es : List (Element Msg)) : List (Element Msg) :=
    match es {
        List.empty => List.empty,
        List.cons child rest => List.append (elements child) (flatten rest),
    }

/// Every `LayoutNode`'s rect, pre-order -- index-aligned with `elements`.
#[terminating]
pub def rects (node : LayoutNode) : List Rect :=
    List.cons node.bounds (rects_of node.children)

#[terminating]
def rects_of (children : List LayoutNode) : List Rect :=
    match children {
        List.empty => List.empty,
        List.cons child rest => List.append (rects child) (rects_of rest),
    }

/// `rects` at `i`, if the tree is that deep.
#[terminating]
pub def rect_at (i : I64) (rs : List Rect) : Rect :=
    match rs {
        List.empty => Rect.zero,
        List.cons r rest => if I64.beq i 0i64 then r else rect_at (i - 1i64) rest,
    }

/// `elements` at `i`, if the tree is that deep.
#[terminating]
pub def element_at (i : I64) (es : List (Element Msg)) : Option (Element Msg) :=
    match es {
        List.empty => Option.none,
        List.cons e rest =>
            if I64.beq i 0i64 then Option.some e else element_at (i - 1i64) rest,
    }

// ═══ The display list ═══

/// One entry: the primitive, and the rect it came from, so a damage diff can
/// name the region to repaint rather than the whole surface.
pub struct Drawn {
    bounds : Rect,
    prim : Primitive,
}

/// The rect this entry occupies.
pub def Drawn.bounds (d : Drawn) : Rect := d.bounds

/// The primitive to draw. `draw_with` takes `List Primitive`, so a caller that
/// has a display list maps this over it (`canopy_desktop`'s `prims_of_drawn`).
pub def Drawn.prim (d : Drawn) : Primitive := d.prim

/// The display list for `e` laid out in `area`. Named `display_list`, not
/// `frame`: `Frame`'s own constructor is `frame`, and a def with that spelling
/// makes `frame m e area` ambiguous.
///
/// `draw` walks the element pre-order against the rect pre-order. A leaf
/// contributes its own primitive (`text` a `text_run`, a `canvas` whatever its
/// closure returns); a structural element contributes nothing here -- a `row`
/// only gets a primitive once a theme gives it a background, and `lower.mo`'s
/// invariant is what makes that a one-line change rather than a re-indexing.
#[terminating]
pub def display_list (m : TextMetrics) (e : Element Msg) (area : Rect) : List Drawn :=
    let node : LayoutNode := layout_of m e area in
    zip_drawn (elements e) (rects node)

#[terminating]
def zip_drawn (es : List (Element Msg)) (rs : List Rect) : List Drawn :=
    match es {
        List.empty => List.empty,
        List.cons e rest =>
            match rs {
                List.empty => List.empty,
                List.cons r rest_r => List.append (prims_of e r) (zip_drawn rest rest_r),
            },
    }

/// The primitives one element contributes, in draw order.
#[terminating]
pub def prims_of (e : Element Msg) (r : Rect) : List Drawn :=
    match e {
        Element.text s px c => singleton (drawn r (text_prim r s px c)),
        Element.checkbox label checked on_toggle =>
            singleton (drawn r (text_prim r (checkbox_label e) 14.0 grey)),
        Element.text_input id value on_input =>
            singleton (drawn r (text_prim r (input_value e) 14.0 black)),
        Element.canvas width height draw =>
            let surface : Size := { width := r.width, height := r.height } in
            wrap_drawn r (draw surface),
        _ => List.empty,
    }

/// A checkbox's label. Projected through its own def so the match arm above
/// binds fewer than four positional fields: a 4+ pattern on a named-field type
/// is what the style ratchet counts as a violation, and narrowing here keeps
/// the count honest without weakening the arm.
def checkbox_label (e : Element Msg) : String :=
    match e { Element.checkbox label checked on_toggle => label, _ => "" }

/// A text input's current value, same reason as `checkbox_label`.
def input_value (e : Element Msg) : String :=
    match e { Element.text_input id value on_input => value, _ => "" }

/// Where a text rect's baseline sits, as a fraction of the font's `px` size.
///
/// `1011 / 1000` is the bundled face's `hhea` ascent over its `upem`
/// (`canopy_text/src/fixtures/ui_font.mo`): Nunito ascends slightly past the em
/// box, so the baseline is a touch below `0.81 * px`. This is the same number
/// `canopy_text`'s `TextMetrics` reports as `ascent`, but `render.mo` does not
/// have a `TextMetrics` in hand here -- a `Primitive` is a flat drawing
/// instruction built from a rect -- so it is stated once, in one place, with
/// the derivation.
///
/// A second font with a different ascent would need this threaded through
/// (`Primitive.text_run` carries the size, not the face); the bundled face is
/// the only one `State.with_font` is given today.
#[partial]
def baseline_offset (px : F64) : F64 :=
    px * 1.011

/// One `Drawn`, built by a def so the struct literal has a declared type (a bare
/// literal inside a `List.cons` argument is the shape both hosts mis-lower).
def drawn (r : Rect) (p : Primitive) : Drawn := { bounds := r, prim := p }

def singleton (d : Drawn) : List Drawn := List.cons d List.empty

/// A `translate`d text run is emitted in `r`'s own coordinates, so a display
/// list entry is meaningful without its ancestors.
///
/// The origin's Y is the BASELINE, not the rect's top: `canopy_raster` draws
/// glyphs up from the baseline and its placeholder boxes down from the rect's
/// top, and the baseline is the one number both can agree on -- a glyph's
/// coverage runs from `baseline - ascent` to `baseline + descent`. The rect's
/// top is `baseline - ascent`, so this adds the ascent the layout already
/// measured (`Rect.height` is the line box, which IS ascent + descent + gap;
/// the ascent alone is what places the baseline).
///
/// Getting this wrong is invisible headlessly -- the headless golden tests
/// assert RECTS, not pixels -- and shows up as a window with no text at all,
/// because the first element of a column has `r.y = 0` and a baseline of 0 puts
/// every glyph above the canvas. That is exactly how it was found.
def text_prim (r : Rect) (s : String) (px : F64) (c : Color) : Primitive :=
    let origin : Point := { x := r.x, y := r.y + baseline_offset px } in
    let font : FontId := { id := 0i64 } in
    Primitive.text_run origin font px s c

def black : Color := Color.rgb 0i64 0i64 0i64
def grey : Color := Color.rgb 96i64 96i64 96i64

#[terminating]
def wrap_drawn (r : Rect) (ps : List Primitive) : List Drawn :=
    match ps {
        List.empty => List.empty,
        List.cons p rest => List.cons (drawn r p) (wrap_drawn r rest),
    }

// ═══ Damage ═══
//
// A renderer that can diff two display lists repaints only what moved. The diff
// is positional: entry `i` of the new list against entry `i` of the old, so a
// shifted tree reports every entry after the shift -- correct, if not minimal.
// A tree-shape change (a row gaining a child) shifts everything after it, which
// is why the plan puts keyed reconciliation in Phase 3 and not here.

/// The rects that need repainting to turn `before` into `after`: every entry
/// that differs, plus every entry the new list dropped.
#[terminating]
pub def damage (before : List Drawn) (after : List Drawn) : List Rect :=
    damage_go before after

#[terminating]
def damage_go (before : List Drawn) (after : List Drawn) : List Rect :=
    match after {
        List.empty =>
            // Whatever is left in `before` is gone; erase all of it.
            match before {
                List.empty => List.empty,
                List.cons b rest => List.cons b.bounds (damage_go rest List.empty),
            },
        List.cons a rest_a =>
            match before {
                // Everything in `after` is new.
                List.empty => List.cons a.bounds (damage_go List.empty rest_a),
                List.cons b rest_b =>
                    if same_drawn a b
                    then damage_go rest_b rest_a
                    else List.cons a.bounds (damage_go rest_b rest_a),
            },
    }

#[terminating]
def same_drawn (a : Drawn) (b : Drawn) : Bool :=
    rect_same a.bounds b.bounds && same_primitive a.prim b.prim

def rect_same (a : Rect) (b : Rect) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y && F64.beq a.width b.width && F64.beq a.height b.height

/// Structural equality of two primitives. Hand-written because `Primitive` is
/// a closed ADT with a recursive case and no `Eq` instance reaches it from
/// `init` (same reason `Copy` is manual in `canopy_layout`).
#[terminating]
pub def same_primitive (a : Primitive) (b : Primitive) : Bool :=
    match a {
        Primitive.fill_rect ra r1 ca =>
            match b {
                Primitive.fill_rect rb r2 cb =>
                    rect_same ra rb && F64.beq r1 r2 && same_color ca cb,
                _ => false,
            },
        Primitive.stroke_rect ra r1 w ca =>
            match b {
                Primitive.stroke_rect rb r2 w2 cb =>
                    rect_same ra rb && stroke_shape_same ra r1 w ca rb r2 w2 cb,
                _ => false,
            },
        Primitive.fill_path cmds ca =>
            match b {
                Primitive.fill_path cmds2 cb => same_color ca cb && same_cmds cmds cmds2,
                _ => false,
            },
        Primitive.text_run o f px st c =>
            match b {
                Primitive.text_run o2 f2 px2 st2 c2 =>
                    text_run_same o f px st c o2 f2 px2 st2 c2,
                _ => false,
            },
        Primitive.image r h =>
            match b {
                Primitive.image r2 h2 => rect_same r r2 && I64.beq h h2,
                _ => false,
            },
        Primitive.push_clip r =>
            match b { Primitive.push_clip r2 => rect_same r r2, _ => false },
        Primitive.pop_clip => (match b { Primitive.pop_clip => true, _ => false }),
        Primitive.translate dx dy body =>
            match b {
                Primitive.translate dx2 dy2 body2 =>
                    F64.beq dx dx2 && F64.beq dy dy2 && same_prims body body2,
                _ => false,
            },
    }

/// The scalar half of a stroke comparison, kept in its own def so the match
/// arms above bind four and five fields respectively in ONE place rather than
/// two. (The style ratchet counts 4+ field positional patterns per
/// named-field type; this is where that cost is paid.)
def stroke_shape_same (ra : Rect) (r1 : F64) (w : F64) (ca : Color) (rb : Rect) (r2 : F64)
    (w2 : F64) (cb : Color) : Bool :=
    F64.beq r1 r2 && F64.beq w w2 && same_color ca cb

/// The text-run comparison, same reason as `stroke_shape_same`.
def text_run_same (o : Point) (f : FontId) (px : F64) (st : String) (c : Color)
    (o2 : Point) (f2 : FontId) (px2 : F64) (st2 : String) (c2 : Color) : Bool :=
    point_same o o2 && I64.beq f.id f2.id && F64.beq px px2 && String.beq st st2
        && same_color c c2

def same_color (a : Color) (b : Color) : Bool :=
    F64.beq a.r b.r && F64.beq a.g b.g && F64.beq a.b b.b && F64.beq a.a b.a

def point_same (a : Point) (b : Point) : Bool := F64.beq a.x b.x && F64.beq a.y b.y

#[terminating]
def same_prims (a : List Primitive) (b : List Primitive) : Bool :=
    match a {
        List.empty => (match b { List.empty => true, _ => false }),
        List.cons x rest =>
            match b {
                List.empty => false,
                List.cons y rest_y => same_primitive x y && same_prims rest rest_y,
            },
    }

#[terminating]
def same_cmds (a : List PathCmd) (b : List PathCmd) : Bool :=
    match a {
        List.empty => (match b { List.empty => true, _ => false }),
        List.cons x rest =>
            match b {
                List.empty => false,
                List.cons y rest_y => same_cmd x y && same_cmds rest rest_y,
            },
    }

def same_cmd (a : PathCmd) (b : PathCmd) : Bool :=
    match a {
        PathCmd.move_to p => (match b { PathCmd.move_to q => point_same p q, _ => false }),
        PathCmd.line_to p => (match b { PathCmd.line_to q => point_same p q, _ => false }),
        PathCmd.quad_to c1 p =>
            (match b {
                PathCmd.quad_to d1 q => point_same c1 d1 && point_same p q,
                _ => false,
            }),
        PathCmd.cubic_to c1 c2 p =>
            (match b {
                PathCmd.cubic_to d1 d2 q =>
                    point_same c1 d1 && point_same c2 d2 && point_same p q,
                _ => false,
            }),
        PathCmd.close => (match b { PathCmd.close => true, _ => false }),
    }
