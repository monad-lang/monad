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
        Element.styled kind child => List.cons child List.empty,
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

/// One entry: the primitive, the rect it came from, and the KEY of the element
/// that produced it.
///
/// The rect is what a damage diff names to repaint a region rather than the whole
/// surface. The key is what lets that diff match an entry across frames when the
/// tree SHAPE changed: a `keyed` element keeps its identity while a sibling is
/// inserted above it, so its pixels are not repainted for having moved. A
/// keyless element answers `""` and is matched by position, which is the
/// documented fallback (`canopy::types`' `Element.key`).
pub struct Drawn {
    bounds : Rect,
    prim : Primitive,
    key : String := "",
    /// The nearest enclosing `Element.styled` tag, or `""`. What a theme matches
    /// on to decide which entries want chrome, so it never has to know an
    /// element's index.
    style : String := "",
}

/// The rect this entry occupies.
pub def Drawn.bounds (d : Drawn) : Rect := d.bounds

/// The primitive to draw. `draw_with` takes `List Primitive`, so a caller that
/// has a display list maps this over it (`canopy_desktop`'s `prims_of_drawn`).
pub def Drawn.prim (d : Drawn) : Primitive := d.prim

/// The key of the element this entry came from, or `""` for an anonymous one.
pub def Drawn.key (d : Drawn) : String := d.key

/// Whether this entry may be matched to another frame by key rather than by
/// position. Not reachable as `d.is_keyed` (see `same_key`).
pub def Drawn.is_keyed (d : Drawn) : Bool := Bool.not (String.is_empty d.key)

/// The style tag this entry carries, or `""`.
pub def Drawn.style (d : Drawn) : String := d.style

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
    walk e node "" ""

/// The display list, as a REAL recursion over the element tree and the layout tree
/// together.
///
/// The flat version zipped `elements e` against `rects node`, which is the same
/// order but loses the SUBTREE boundaries -- and both a style tag and a key are
/// exactly pieces of state that have to reach a subtree and stop. Walking both trees
/// together gives each a natural scope: `Element.keyed k child` stamps `child`'s
/// entries with `k` and `Element.styled tag child` stamps them with `tag`, neither
/// reaching outside its own subtree.
///
/// **Inherited, not per-element.** A widget is a COMPOSITION -- a button is a label
/// inside a padded container inside a row -- so the entries that draw it come from
/// three different elements, and only the outermost is keyed and tagged. Stamping
/// each element's own key alone would leave a button's box anonymous and untinted,
/// and the first version of this did exactly that. Inheritance is what makes
/// `button`, `card` and every other builder work without each inner node repeating
/// the key.
///
/// `elements`/`rects` stay the flat walk the router indexes by; that this function's
/// output is index-aligned with them is pinned by a test.
#[terminating]
def walk (e : Element Msg) (node : LayoutNode) (outer_style : String) (outer_key : String)
    : List Drawn :=
    let here : String := style_under outer_style (Element.style e) in
    let key : String := key_under outer_key (Element.key e) in
    let own : List Drawn :=
        with_style_tag here (with_key_tag key (prims_of e node.bounds)) in
    List.append own (walk_children (direct_children e) node.children here key)

#[terminating]
def walk_children (es : List (Element Msg)) (nodes : List LayoutNode) (style : String)
    (key : String) : List Drawn :=
    match es {
        List.empty => List.empty,
        List.cons e rest =>
            match nodes {
                List.empty => List.empty,
                List.cons n rest_n =>
                    List.append (walk e n style key) (walk_children rest rest_n style key),
            },
    }

/// The style a child of a node in `outer` inherits: the child's own tag wins, and
/// an untagged child keeps what it was given.
pub def style_under (outer : String) (own : String) : String :=
    if String.is_empty own then outer else own

/// The key a child of a node in `outer` inherits: the child's own key wins, and an
/// unkeyed child keeps what it was given.
pub def key_under (outer : String) (own : String) : String :=
    if String.is_empty own then outer else own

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
        // A slider draws its track and its knob here rather than in a theme: the
        // track's extent is a LAYOUT fact (the box the solver gave it), and the
        // knob's position is the value's. A theme's job is colour, which is why
        // the two fills below are neutral greys a `styled` tag can recolour.
        Element.image width height handle => singleton (drawn r (Primitive.image r handle)),
        Element.slider id value lo hi on_change =>
            slider_prims r value lo hi,
        _ => List.empty,
    }

/// A slider's track and knob, in `r`'s coordinates.
///
/// The value-to-position map is `(value - lo) / (hi - lo)`, clamped: a model that
/// holds a value outside its own range draws its knob at the end rather than off
/// the track, which is what makes a bad model value visible instead of invisible.
def slider_prims (r : Rect) (value : F64) (lo : F64) (hi : F64) : List Drawn :=
    let track_h : F64 := 4.0 in
    let knob : F64 := r.height * 0.6 in
    let t : F64 := slider_fraction value lo hi in
    let usable : F64 := r.width - knob in
    let cx : F64 := r.x + usable * t in
    let cy : F64 := r.y + (r.height - knob) / 2.0 in
    let track : Rect := { x := r.x, y := r.y + track_h, width := r.width, height := track_h } in
    let k : Rect := { x := cx, y := cy, width := knob, height := knob } in
    let bar : Drawn := drawn track (Primitive.fill_rect track (track.height / 2.0) track_grey) in
    let grip : Drawn := drawn k (Primitive.fill_rect k (knob / 2.0) knob_grey) in
    List.cons bar (List.cons grip List.empty)

/// Where a slider's knob sits along its track, in `[0, 1]`.
pub def slider_fraction (value : F64) (lo : F64) (hi : F64) : F64 :=
    let span : F64 := hi - lo in
    if F64.beq span 0.0
    then 0.0
    else
        let raw : F64 := (value - lo) / span in
        if F64.gt raw 1.0 then 1.0 else if F64.gt 0.0 raw then 0.0 else raw

/// The value a knob at fraction `t` along a track reports.
pub def slider_value (t : F64) (lo : F64) (hi : F64) : F64 :=
    let clamped : F64 := if F64.gt t 1.0 then 1.0 else if F64.gt 0.0 t then 0.0 else t in
    lo + (hi - lo) * clamped

def track_grey : Color := Color.rgb 200i64 200i64 208i64
def knob_grey : Color := Color.rgb 70i64 74i64 86i64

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

/// One `Drawn` carrying its element's key.
def drawn_keyed (r : Rect) (p : Primitive) (k : String) (s : String) : Drawn :=
    let d : Drawn := { bounds := r, prim := p, key := k, style := s } in d

/// One `Drawn` carrying a key and a style tag.
def drawn_styled (r : Rect) (p : Primitive) (k : String) (s : String) : Drawn :=
    let d : Drawn := { bounds := r, prim := p, key := k, style := s } in d

/// `ds` with every entry stamped by `e`'s key. This is how an element's identity
/// reaches its primitives: the walk knows the element, `prims_of` knows only the
/// primitive.
#[terminating]
def with_key_tag (k : String) (ds : List Drawn) : List Drawn :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (drawn_keyed d.bounds d.prim k d.style) (with_key_tag k rest),
    }

/// `ds` with every entry's style tag set to `s`.
#[terminating]
def with_style_tag (s : String) (ds : List Drawn) : List Drawn :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (drawn_styled d.bounds d.prim d.key s) (with_style_tag s rest),
    }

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
// A renderer that can diff two display lists repaints only what moved. Two
// questions have to be answered by the same walk, and this module's first
// answer (a positional diff) got the second one wrong:
//
//   1. **Did this entry change?** A rect and a primitive are the whole of a
//      drawing, so "the same bounds and the same primitive" is "nothing to do".
//   2. **Did this entry MOVE?** A positional answer -- entry `i` against entry
//      `i` -- reports every entry after an insertion as changed, even though
//      nothing about them differs. That is a full-frame upload for a list that
//      gained one row, which is the cost this whole mechanism exists to avoid.
//
// So matching is by identity rather than by index: an entry is unchanged when
// its counterpart is ANYWHERE in the other list. `Drawn` carries the element's
// KEY for exactly this (`canopy::types`' `Element.key`), so a `keyed` or
// `text_input`/`scrollable` entry is identified by what it IS, not by where it
// sits; an anonymous entry falls back to its geometry, which is all it has.
//
// A key cannot *save* a repaint for an entry that moved: the old rect has to be
// erased and the new one drawn, whatever the entry is called. What it buys is
// an exact answer when an entry is present-but-different versus absent, so an
// identity swap (one widget replaced by another at the same rect) repaints and
// a reorder does not.

/// The rects that need repainting to turn `before` into `after`: every entry
/// the new list has that the old one did not, and every entry the old one had
/// that the new one does not.
///
/// Rect-deduplicated, so a changed primitive that stayed in place -- the count
/// in a label, the commonest repaint there is -- reports its rect ONCE rather
/// than once per side.
#[terminating]
pub def damage (before : List Drawn) (after : List Drawn) : List Rect :=
    dedupe (List.append (missing_from after before) (missing_from before after))

/// Every entry of `xs` with no counterpart in `ys`, as the rect it occupies.
#[terminating]
def missing_from (xs : List Drawn) (ys : List Drawn) : List Rect :=
    missing_sh (Shared.of ys) xs

/// `missing_from` with the other list as a handle, since every entry scans it.
#[terminating]
def missing_sh (ys : Shared (List Drawn)) (xs : List Drawn) : List Rect :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            if present_in (Shared.get ys) x
            then missing_sh ys rest
            else List.cons x.bounds (missing_sh ys rest),
    }

/// Whether `d` has a counterpart in `ds`.
#[terminating]
pub def present_in (ds : List Drawn) (d : Drawn) : Bool :=
    present_sh ds (Shared.of d)

#[terminating]
def present_sh (ds : List Drawn) (h : Shared Drawn) : Bool :=
    match ds {
        List.empty => false,
        List.cons y rest => if same_drawn (Shared.get h) y then true else present_sh rest h,
    }

/// Whether two display-list entries are the same drawing in the same place, with
/// the same identity.
///
/// Two KEYED entries must agree on the key: "the widget called `q`" and "the
/// widget called `r`" are different widgets even when they happen to draw the
/// same glyphs at the same place. An anonymous entry has no identity to compare,
/// so geometry decides -- which is the documented fallback, not a special case.
#[terminating]
pub def same_drawn (a : Drawn) (b : Drawn) : Bool :=
    same_key a b && rect_same a.bounds b.bounds && same_primitive a.prim b.prim

/// Whether two entries' keys agree, treating two anonymous entries as agreeing
/// (they have no identity to disagree about).
///
/// Spelled through the accessors rather than `a.is_keyed`: `x.f` on a struct is
/// FIELD access in Monad, always, so a def called `Drawn.is_keyed` cannot be
/// reached as `d.is_keyed` -- the checker reports "field pattern names a field
/// the constructor doesn't have". Every `.f` in this module is a real field.
def same_key (a : Drawn) (b : Drawn) : Bool :=
    let ka : String := a.key in
    let kb : String := b.key in
    same_key_str ka kb

/// The key rule itself, from the two strings.
def same_key_str (ka : String) (kb : String) : Bool :=
    if String.is_empty ka
    then String.is_empty kb
    else if String.is_empty kb then false else String.beq ka kb

/// `rs` without exact duplicates, first occurrence kept.
///
/// The two lists being merged name the SAME rect when an entry changed in place
/// -- its old drawing and its new one occupy one region -- so keeping both would
/// make a caller upload the same pixels twice.
pub def dedupe (rs : List Rect) : List Rect :=
    List.reverse (dedupe_go rs List.empty)

/// `xs`, keeping one of each rect, into `acc` (a reverse accumulator).
#[terminating]
def dedupe_go (xs : List Rect) (acc : List Rect) : List Rect :=
    match xs {
        List.empty => acc,
        List.cons x rest =>
            if rect_in acc x then dedupe_go rest acc else dedupe_go rest (List.cons x acc),
    }

/// Whether `rs` contains a rect equal to `r`.
#[terminating]
def rect_in (rs : List Rect) (r : Rect) : Bool :=
    match rs {
        List.empty => false,
        List.cons y rest => if rect_same r y then true else rect_in rest r,
    }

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
