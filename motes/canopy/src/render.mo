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
use canopy_layout {Axis, LayoutNode, Point, Rect, Size}
use canopy_paint {Color, PathCmd}
use lib::types {Element, FontId, Primitive, SliderColors}
use canopy_layout {TextMetrics}
use lib::display {
    Chrome, DisplayItem, DisplayList, Drawn, Overlay, display_list_of, draws_of, offset_items,
}
use lib::lower {tree_spec, layout_of}
use lib::widget {
    WidgetId, WidgetState, WidgetState.hovered, WidgetState.pressed, WidgetState.focused,
    WidgetState.scroll, WidgetState.caret, WidgetState.anchor, WidgetStates,
    ScrollExtent, ScrollExtents,
}

// ═══ Flattening ═══

/// Every element of `e`, pre-order (an element, then its children, left to right).
///
/// The INDEX in this list is the element's path for the frame: hit-testing,
/// drawing and focus all address nodes by it. It is derived, not stored, so it
/// costs no allocation per node and cannot fall out of step with the tree.
///
/// ## The order IS the contract
///
/// This is not an implementation detail a caller should avoid depending on. The
/// pre-order is what makes two separate things true, and both would break together:
///
///   * **Paint order.** The display list is built in this order, so a later element
///     draws over an earlier one -- which is how a `stack`'s later layer covers an
///     earlier one, and how a popup layered over a page is visible.
///   * **Hit order.** `route.hit_index` keeps the LAST element whose rect contains the
///     point, precisely because pre-order means "later is on top". That rule is only
///     sound because paint order and this walk agree.
///
/// So a change here is a change to what a click lands on. `event_tests.mo` and
/// `a11y_tests.mo` derive a widget's index from `event.topmost` rather than assuming a
/// position, which is the habit to keep for a test; but a caller that needs "the
/// topmost thing at this point" is entitled to rely on the order this returns, and the
/// tests in `render_tests`/`widgets_tests` pin it.
///
/// What is NOT promised: that a particular widget contributes a particular NUMBER of
/// entries. A `button` is a button plus its label, a `styled` adds a wrapper, and a
/// popup adds a layer -- so a count is a fact about today's lowering, not a contract.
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
        // A checkbox now carries its mark and label as a child element, the same
        // shape a button's label has. Without this arm the layout gave the child a
        // rect and the renderer never walked it, so the control simply vanished.
        Element.checkbox label checked on_toggle => List.cons label List.empty,
        Element.button label on_press => List.cons label List.empty,
        Element.container padding width height child => container_children e,
        Element.scrollable sid child => List.cons child List.empty,
        Element.keyed key child => List.cons child List.empty,
        Element.styled kind child => List.cons child List.empty,
        Element.splitter id axis size grip step on_move first second => splitter_children e,
        _ => List.empty,
    }

/// A splitter's two panes, in layout order.
///
/// The GRIP is deliberately absent: it is a SPEC node (so the router can hit-test
/// its rect) but not an element, and `elements` must hand back exactly one entry
/// per ELEMENT or every index after the splitter drifts. `lower.mo`'s module note
/// is the contract; this def is where the splitter keeps it.
#[terminating]
def splitter_children (e : Element Msg) : List (Element Msg) :=
    match e {
        Element.splitter id axis size grip step on_move first second =>
            List.cons first (List.cons second List.empty),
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

// `Drawn`, `DisplayItem` and `DisplayList` live in `lib::display` now: a theme
// paints chrome items rather than per-entry tags, and a shell needs the whole
// item stream (clips, caret, selection), not just the primitives.

/// The display list for `e`, with no runtime state. The compatibility entry point
/// for callers that only paint primitives; a shell uses `display_items_state`.
///
/// Named `display_list`, not `frame`: `Frame`'s own constructor is `frame`, and a
/// def with that spelling makes `frame m e area` ambiguous.
pub def display_list (m : TextMetrics) (e : Element Msg) (area : Rect) : List Drawn :=
    draws_of (DisplayList.items (display_items m e area))

/// The item stream for `e` with an empty widget table.
pub def display_items (m : TextMetrics) (e : Element Msg) (area : Rect) : DisplayList :=
    display_items_state m WidgetStates.empty e area

/// Walk the element tree and the layout tree together, producing the item stream a
/// themed renderer consumes.
///
/// The walk threads three pieces of state that must stop at a subtree boundary:
/// the inherited key, the inherited style tag (for the compatibility `style`
/// field), and the current clip. It also returns the next pre-order index so a
/// `chrome` item can carry the styled node's own path.
pub def display_items_state (m : TextMetrics) (ws : WidgetStates) (e : Element Msg)
    (area : Rect) : DisplayList :=
    let node : LayoutNode := layout_of m e area in
    let walked : Walk := walk_items m ws e node "" "" Option.none area 0i64 in
    display_list_of walked.items

/// The scroll extents of `e`: one per `scrollable`, in pre-order, with the
/// region's own pre-order index in `path`.
pub def scroll_extents (m : TextMetrics) (e : Element Msg) (area : Rect) : ScrollExtents :=
    let node : LayoutNode := layout_of m e area in
    let walked : ExtentWalk := extent_walk e node 0i64 in
    let e2 : ScrollExtents := { items := walked.items } in e2

/// One element's extents and the next free pre-order index.
///
/// The index has to travel with the extents: a scroll region's `path` is what
/// `record_extents` files `max_scroll` under, and the router reads that slot by
/// the SAME index. Advancing a sibling by one (rather than by the preceding
/// subtree's size) would give every later region a path the router never uses.
struct ExtentWalk {
    items : List ScrollExtent,
    next : I64,
}

def mk_extent_walk (items : List ScrollExtent) (next : I64) : ExtentWalk :=
    { items := items, next := next }

#[terminating]
def extent_walk (e : Element Msg) (node : LayoutNode) (path : I64) : ExtentWalk :=
    match e {
        Element.scrollable sid child =>
            let viewport_bottom : F64 := node.bounds.y + node.bounds.height in
            let bottom : F64 := subtree_bottom node.children viewport_bottom in
            // `content` is a HEIGHT, because `WidgetState.with_extent` subtracts
            // the viewport height. An absolute bottom would add the region's own
            // y offset to every maximum, so a list below a heading would scroll
            // past its last row and refuse to move for that same distance going
            // back.
            let content : F64 := F64.sub bottom node.bounds.y in
            let here : ScrollExtent :=
                ScrollExtent.of path sid content (node.bounds.height) in
            let inner : ExtentWalk :=
                match node.children {
                    List.empty => mk_extent_walk List.empty (I64.add path 1i64),
                    List.cons cn _ => extent_walk child cn (I64.add path 1i64),
                } in
            mk_extent_walk (List.cons here inner.items) inner.next,
        _ => extent_children (direct_children e) node.children (I64.add path 1i64),
    }

#[terminating]
def extent_children (es : List (Element Msg)) (nodes : List LayoutNode) (path : I64)
    : ExtentWalk :=
    match es {
        List.empty => mk_extent_walk List.empty path,
        List.cons e rest =>
            match nodes {
                List.empty => mk_extent_walk List.empty path,
                List.cons n rest_n =>
                    let here : ExtentWalk := extent_walk e n path in
                    let there : ExtentWalk := extent_children rest rest_n here.next in
                    mk_extent_walk (List.append here.items there.items) there.next,
            },
    }

/// One element's walk: the items and the next free pre-order index.
struct Walk {
    items : List DisplayItem,
    next : I64,
}

def mk_walk (items : List DisplayItem) (next : I64) : Walk :=
    { items := items, next := next }

#[terminating]
def walk_items (m : TextMetrics) (ws : WidgetStates) (e : Element Msg) (node : LayoutNode)
    (outer_style : String) (outer_key : String) (control : Option WidgetId) (clip : Rect)
    (path : I64) : Walk :=
    match e {
        Element.scrollable sid child =>
            walk_scroll m ws sid child node outer_key control clip path,
        _ => walk_plain m ws e node outer_style outer_key control clip path,
    }

/// A scroll region: clip to the viewport, walk the child, shift its items by the
/// current offset, and close the clip.
///
/// The content extent is read from the laid-out subtree's bottom edge. A real
/// `LayoutSpec.scroll` will carry it explicitly; until then the solver already
/// places overflowing children past the viewport, so the union of their rects is
/// the honest answer.
#[terminating]
def walk_scroll (m : TextMetrics) (ws : WidgetStates) (sid : String) (child : Element Msg)
    (node : LayoutNode) (outer_key : String) (control : Option WidgetId) (clip : Rect)
    (path : I64) : Walk :=
    let key : String := key_under outer_key sid in
    let viewport : Rect := node.bounds in
    let id : WidgetId := widget_id path sid in
    let s : WidgetState := WidgetStates.get ws id in
    let bottom : F64 := subtree_bottom node.children (viewport.y + viewport.height) in
    let max : F64 := F64.max 0.0 (bottom - (viewport.y + viewport.height)) in
    let off : F64 := clamp_scroll (WidgetState.scroll s) max in
    let clip2 : Rect := Rect.intersect clip viewport in
    let inner : Walk :=
        match node.children {
            List.empty => mk_walk List.empty (I64.add path 1i64),
            List.cons child_node _ =>
                walk_items m ws child child_node "" key control clip2 (I64.add path 1i64),
        } in
    let shifted : List DisplayItem := offset_items inner.items 0.0 (0.0 - off) in
    let opened : List DisplayItem := List.cons (DisplayItem.push_clip viewport) List.empty in
    let closed : List DisplayItem := List.cons DisplayItem.pop_clip List.empty in
    mk_walk (List.append opened (List.append shifted closed)) inner.next

/// The ordinary element: chrome for a styled node, its own primitives, then its
/// children.
#[terminating]
def walk_plain (m : TextMetrics) (ws : WidgetStates) (e : Element Msg) (node : LayoutNode)
    (outer_style : String) (outer_key : String) (control : Option WidgetId) (clip : Rect)
    (path : I64) : Walk :=
    let here_style : String := style_under outer_style (Element.style e) in
    let here_key : String := key_under outer_key (Element.key e) in
    let control2 : Option WidgetId :=
        if is_control e then Option.some (widget_id path (Element.key e)) else control in
    let chrome : List DisplayItem :=
        if String.is_empty (Element.style e)
        then List.empty
        else
            let s : WidgetState := WidgetStates.get ws (chrome_id e here_key path control) in
            List.cons
                (DisplayItem.chrome
                    (Chrome.of (Element.style e) node.bounds clip here_key path
                        (WidgetState.hovered s) (WidgetState.pressed s)
                        (WidgetState.focused s)))
                List.empty in
    let own : List DisplayItem :=
        match e {
            Element.text_input id value px ink on_input =>
                input_items m ws value px ink id node.bounds clip here_key path here_style,
            _ => draw_items (prims_of m e node.bounds) clip here_key path here_style,
        } in
    let kids : Walk :=
        walk_children_items m ws (direct_children e) node.children here_style here_key control2
            clip (I64.add path 1i64) in
    mk_walk (List.append chrome (List.append own kids.items)) kids.next

/// The widget-state identity a styled element's chrome should read.
///
/// The runtime files an interactive control's state under its OWN key/path, while
/// a styled wrapper is a different element. The nearest interactive ANCESTOR wins
/// (a button's label lives inside the button); an ancestor-less wrapper falls
/// back to the first keyed descendant (a text input's id is on the field inside
/// its padded box).
///
/// This is a bridge, not the final identity scheme: `WidgetIds` will make the
/// renderer, router and theme read one index-aligned list. Until then this is
/// what makes hover and focus visibly attach to the right widget.
def chrome_id (e : Element Msg) (here_key : String) (path : I64)
    (control : Option WidgetId) : WidgetId :=
    match control {
        Option.some id => id,
        Option.none =>
            match keyed_control_in (direct_children e) {
                Option.some k => widget_id path k,
                Option.none =>
                    if String.is_empty here_key
                    then descendant_id (direct_children e) path
                    else widget_id path here_key,
            },
    }

/// The key of the first keyed interactive descendant, if there is one. A text
/// input's id is on the field inside its padded/tagged box; the box's inherited
/// key (a surrounding card's, say) is the WRONG identity for the field's focus.
#[terminating]
def keyed_control_in (es : List (Element Msg)) : Option String :=
    match es {
        List.empty => Option.none,
        List.cons e rest =>
            if Bool.and (is_control e) (Bool.not (String.is_empty (Element.key e)))
            then Option.some (Element.key e)
            else
                match keyed_control_in (direct_children e) {
                    Option.some k => Option.some k,
                    Option.none => keyed_control_in rest,
                },
    }

/// The first descendant with a non-empty key, or an anonymous id at `path`.
#[terminating]
def descendant_id (es : List (Element Msg)) (path : I64) : WidgetId :=
    match es {
        List.empty => WidgetId.at path,
        List.cons e rest =>
            if String.is_empty (Element.key e)
            then descendant_id (direct_children e) path
            else widget_id path (Element.key e),
    }

/// Whether an element is one the runtime files interaction state for.
def is_control (e : Element Msg) : Bool :=
    match e {
        Element.button label on_press => true,
        Element.checkbox label checked on_toggle => true,
        Element.text_input id value px ink on_input => true,
        Element.slider id value lo hi colors on_change => true,
        Element.splitter id axis size grip step on_move first second => true,
        _ => false,
    }

#[terminating]
def walk_children_items (m : TextMetrics) (ws : WidgetStates) (es : List (Element Msg))
    (nodes : List LayoutNode) (style : String) (key : String) (control : Option WidgetId)
    (clip : Rect) (path : I64) : Walk :=
    match es {
        List.empty => mk_walk List.empty path,
        List.cons e rest =>
            match nodes {
                List.empty => mk_walk List.empty path,
                List.cons n rest_n =>
                    let here : Walk := walk_items m ws e n style key control clip path in
                    let there : Walk :=
                        walk_children_items m ws rest rest_n style key control clip here.next in
                    mk_walk (List.append here.items there.items) there.next,
            },
    }

/// A text field: selection behind the value, caret after it, all clipped to the
/// field and shifted horizontally so the caret stays visible.
///
/// The caret/anchor are BYTE offsets (a UTF-8 boundary invariant owned by
/// `canopy::input`), and prefix widths come from the same `TextMetrics` the
/// layout used, so the caret lands exactly where the glyphs were shaped.
def input_items (m : TextMetrics) (ws : WidgetStates) (value : String) (px : F64)
    (ink : Color) (id : String) (r : Rect) (clip : Rect) (key : String) (path : I64)
    (style : String) : List DisplayItem :=
    let s : WidgetState := WidgetStates.get ws (widget_id path id) in
    let caret : I64 := WidgetState.caret s in
    let anchor : I64 := WidgetState.anchor s in
    let text_size : Size := TextMetrics.size_of m value px in
    let text_w : F64 := text_size.width in
    let caret_x : F64 := TextMetrics.prefix m value px caret in
    let visible : F64 := r.width in
    let max_off : F64 := F64.max 0.0 (text_w - visible) in
    let want : F64 := caret_x - (visible - 4.0) in
    let off : F64 := clamp_scroll want max_off in
    let lo : I64 := if I64.lt caret anchor then caret else anchor in
    let hi : I64 := if I64.lt caret anchor then anchor else caret in
    let sel_x : F64 := TextMetrics.prefix m value px lo in
    let sel_w : F64 := F64.max 0.0 (TextMetrics.prefix m value px hi - sel_x) in
    let sel : Rect :=
        { x := r.x + sel_x - off, y := r.y, width := sel_w, height := r.height } in
    let raw_caret_x : F64 := r.x + caret_x - off in
    // The clip is `r`, and a caret whose left edge is exactly the field's right
    // edge draws nothing. Keep the last 1.5 units inside the box so an
    // overflowing value still shows a caret at its end.
    let caret_max : F64 := r.x + F64.max 0.0 (r.width - 1.5) in
    let caret_left : F64 := if F64.gt raw_caret_x caret_max then caret_max else raw_caret_x in
    let caret_rect : Rect :=
        { x := caret_left, y := r.y + 2.0, width := 1.5,
            height := F64.max 0.0 (r.height - 4.0) } in
    let origin : Rect := r in
    let text : Primitive := Primitive.offset (text_prim m origin value px ink) (0.0 - off) 0.0 in
    let selection : List DisplayItem :=
        if I64.beq lo hi
        then List.empty
        else List.cons (DisplayItem.selection (Overlay.of sel clip key path)) List.empty in
    let caret_items : List DisplayItem :=
        if WidgetState.focused s
        then List.cons (DisplayItem.caret (Overlay.of caret_rect clip key path)) List.empty
        else List.empty in
    let d : Drawn := { bounds := r, prim := text, key := key, path := path, style := style } in
    let draw : List DisplayItem := List.cons (DisplayItem.draw d clip) List.empty in
    let inner : List DisplayItem :=
        List.append selection (List.append draw caret_items) in
    List.cons (DisplayItem.push_clip r)
        (List.append inner (List.cons DisplayItem.pop_clip List.empty))

/// The draw items for a primitive list, stamped with the element's identity and
/// the clip in force where they were emitted.
#[terminating]
def draw_items (ds : List Drawn) (clip : Rect) (key : String) (path : I64) (style : String)
    : List DisplayItem :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            let stamped : Drawn := { d with key := key, path := path, style := style } in
            List.cons (DisplayItem.draw stamped clip) (draw_items rest clip key path style),
    }

def widget_id (path : I64) (key : String) : WidgetId :=
    let w : WidgetId := { path := path, key := key } in w

/// The deepest bottom edge of a laid-out subtree, or `base` when it is empty.
#[terminating]
def subtree_bottom (nodes : List LayoutNode) (base : F64) : F64 :=
    match nodes {
        List.empty => base,
        List.cons n rest =>
            let here : F64 := F64.max base (n.bounds.y + n.bounds.height) in
            let below : F64 := subtree_bottom n.children here in
            subtree_bottom rest below,
    }

/// `v` clamped into `[0, max]`.
def clamp_scroll (v : F64) (max : F64) : F64 :=
    if F64.gt v max then max else if F64.gt 0.0 v then 0.0 else v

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
pub def prims_of (m : TextMetrics) (e : Element Msg) (r : Rect) : List Drawn :=
    match e {
        Element.text s px c => singleton (drawn r (text_prim m r s px c)),
        // A canvas closure draws in ITS box's coordinates. Offset every primitive
        // to absolute space here, or a divider in a column draws at the window
        // origin -- visible only when a frame is actually looked at.
        Element.canvas width height draw =>
            let surface : Size := { width := r.width, height := r.height } in
            wrap_drawn_at r (draw surface),
        // A slider draws its track and its knob here rather than in a theme: the
        // track's extent is a LAYOUT fact (the box the solver gave it), and the
        // knob's position is the value's. A theme's job is colour, which is why
        // the two fills below are neutral greys a `styled` tag can recolour.
        Element.image width height handle => singleton (drawn r (Primitive.image r handle)),
        Element.slider id value lo hi colors on_change =>
            slider_prims r value lo hi colors,
        // A splitter's grip is drawn NEUTRAL here for the same reason a slider's
        // track is: the GEOMETRY is a layout fact, and a theme's job is colour. The
        // rect is the box's far edge minus the grip, which is where `lower.mo` put
        // the grip's spec child -- so what a theme colourises and what a pointer
        // hovers are one rectangle.
        Element.splitter id axis size grip step on_move first second =>
            splitter_prims r (splitter_local_size r axis size) axis grip,
        _ => List.empty,
    }

/// The split value a splitter of this box extent actually shows: `size`, clamped
/// into `[0, max]`.
///
/// Clamping here rather than only in the router is what makes a model value that
/// outran the box VISIBLE as a pinned grip instead of as a grip drawn outside the
/// window -- the same reasoning `slider_fraction` clamps a knob into its track.
pub def splitter_local_size (r : Rect) (axis : Axis) (size : F64) : F64 :=
    let room : F64 := F64.max 0.0 (Axis.main axis (rect_size_of r)) in
    if F64.gt size room then room else if F64.gt 0.0 size then 0.0 else size

/// The rect of the grip inside a splitter's box `r`.
///
/// The ONE place the three halves agree: `lower.mo` puts the grip's spec child at
/// `size` on the main axis with `grip` thickness, `prims_of` draws it there, and
/// `event.mo`'s `grip_rect` hands the router the same rectangle. A second copy of
/// this arithmetic is how a grip ends up drawn one place and hovering another.
pub def grip_rect (r : Rect) (axis : Axis) (size : F64) (grip : F64) : Rect :=
    let main : F64 := splitter_local_size r axis size in
    let cross : F64 := Axis.cross axis (rect_size_of r) in
    let origin : Point := Axis.point axis main 0.0 in
    let dims : Size := Axis.size axis grip cross in
    let out : Rect :=
        { x := r.x + origin.x, y := r.y + origin.y, width := dims.width, height := dims.height } in
    out

def rect_size_of (r : Rect) : Size :=
    let s : Size := { width := r.width, height := r.height } in s

/// The grip's neutral fill, for a caller with no theme.
def splitter_prims (r : Rect) (size : F64) (axis : Axis) (grip : F64) : List Drawn :=
    let bar : Rect := grip_rect r axis size grip in
    let ink : Color := Color.rgb 224i64 224i64 232i64 in
    singleton (drawn bar (Primitive.fill_rect bar 0.0 ink))

/// A slider's track and knob, in `r`'s coordinates.
///
/// The value-to-position map is `(value - lo) / (hi - lo)`, clamped: a model that
/// holds a value outside its own range draws its knob at the end rather than off
/// the track, which is what makes a bad model value visible instead of invisible.
def slider_prims (r : Rect) (value : F64) (lo : F64) (hi : F64)
    (colors : SliderColors) : List Drawn :=
    let track_h : F64 := 4.0 in
    let knob : F64 := r.height * 0.6 in
    let t : F64 := slider_fraction value lo hi in
    let usable : F64 := r.width - knob in
    let cx : F64 := r.x + usable * t in
    let cy : F64 := r.y + (r.height - knob) / 2.0 in
    let ty : F64 := r.y + (r.height - track_h) / 2.0 in
    let track : Rect := { x := r.x, y := ty, width := r.width, height := track_h } in
    let filled_w : F64 := F64.max 0.0 (F64.min r.width (cx + knob / 2.0 - r.x)) in
    let filled : Rect := { x := r.x, y := ty, width := filled_w, height := track_h } in
    let k : Rect := { x := cx, y := cy, width := knob, height := knob } in
    let bar : Drawn := drawn track (Primitive.fill_rect track (track_h / 2.0) (SliderColors.track colors)) in
    let portion : Drawn := drawn filled (Primitive.fill_rect filled (track_h / 2.0) (SliderColors.fill colors)) in
    let grip : Drawn := drawn k (Primitive.fill_rect k (knob / 2.0) (SliderColors.knob colors)) in
    List.cons bar (List.cons portion (List.cons grip List.empty))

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

// The baseline is `TextMetrics.ascent`, not a constant. `px * 1.011` happened to
// be Nunito's ascent over its em, so the bundled face looked right and every
// other face was placed wrong -- including the synthetic fixture, whose ascent
// is 0.8 em.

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
def text_prim (m : TextMetrics) (r : Rect) (s : String) (px : F64) (c : Color) : Primitive :=
    let origin : Point := { x := r.x, y := r.y + TextMetrics.ascent m px } in
    let font : FontId := { id := TextMetrics.font m } in
    Primitive.text_run origin font px s c

def black : Color := Color.rgb 0i64 0i64 0i64

#[terminating]
def wrap_drawn_at (r : Rect) (ps : List Primitive) : List Drawn :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            List.cons (drawn r (Primitive.offset p r.x r.y)) (wrap_drawn_at r rest),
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
    missing_sh ys xs

/// `missing_from`'s scan loop; `ys` is read once per entry of `xs` (affine
/// multi-read, tolerated under this mote's `[affine] mode = "warn"`).
#[terminating]
def missing_sh (ys : List Drawn) (xs : List Drawn) : List Rect :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            if present_in ys x
            then missing_sh ys rest
            else List.cons x.bounds (missing_sh ys rest),
    }

/// Whether `d` has a counterpart in `ds`.
#[terminating]
pub def present_in (ds : List Drawn) (d : Drawn) : Bool :=
    present_sh ds d

#[terminating]
def present_sh (ds : List Drawn) (d : Drawn) : Bool :=
    match ds {
        List.empty => false,
        List.cons y rest => if same_drawn d y then true else present_sh rest d,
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
