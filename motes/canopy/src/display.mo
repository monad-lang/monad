/// The display list: what a frame draws, and the structural facts a theme and a
/// damage diff need.
///
/// `Drawn` is one primitive plus its geometry. A `DisplayItem` is the richer
/// stream a renderer consumes:
///
///   * `draw`      -- one primitive, in ABSOLUTE coordinates;
///   * `chrome`    -- one styled element's background box, emitted ONCE at the
///                    element's own layout bounds (not once per descendant
///                    primitive, which is what made a padded button label-sized);
///   * `caret` / `selection` -- overlay geometry a theme colours;
///   * `push_clip` / `pop_clip` -- a scroll viewport or an explicit clip.
///
/// The old `style` field on `Drawn` is kept as a compatibility tag for code that
/// still reads it, but the theme paints from `chrome` items now.
use canopy_layout {Point, Rect}
use canopy_paint {Color, PathCmd}
use lib::types {Primitive}

/// One primitive and the box it came from.
///
/// `bounds` is what a damage diff names; `path` is the element's pre-order index;
/// `key` is its stable identity (inherited from the nearest `keyed` wrapper).
pub struct Drawn {
    bounds : Rect,
    prim : Primitive,
    key : String := "",
    path : I64 := 0,
    style : String := "",
}

pub def Drawn.bounds (d : Drawn) : Rect := d.bounds

pub def Drawn.prim (d : Drawn) : Primitive := d.prim

pub def Drawn.key (d : Drawn) : String := d.key

pub def Drawn.path (d : Drawn) : I64 := d.path

pub def Drawn.style (d : Drawn) : String := d.style

pub def Drawn.is_keyed (d : Drawn) : Bool := Bool.not (String.is_empty d.key)

/// One styled element's background request.
pub struct Chrome {
    tag : String,
    rect : Rect,
    clip : Rect,
    key : String,
    path : I64,
    hovered : Bool,
    pressed : Bool,
    focused : Bool,
}

pub def Chrome.of (tag : String) (rect : Rect) (clip : Rect) (key : String) (path : I64)
    (hovered : Bool) (pressed : Bool) (focused : Bool) : Chrome :=
    { tag := tag, rect := rect, clip := clip, key := key, path := path,
        hovered := hovered, pressed := pressed, focused := focused }

pub def Chrome.tag (c : Chrome) : String := c.tag
pub def Chrome.rect (c : Chrome) : Rect := c.rect
pub def Chrome.clip (c : Chrome) : Rect := c.clip
pub def Chrome.key (c : Chrome) : String := c.key
pub def Chrome.path (c : Chrome) : I64 := c.path
pub def Chrome.hovered (c : Chrome) : Bool := c.hovered
pub def Chrome.pressed (c : Chrome) : Bool := c.pressed
pub def Chrome.focused (c : Chrome) : Bool := c.focused

/// Caret or selection geometry, before a theme colours it.
pub struct Overlay {
    rect : Rect,
    clip : Rect,
    key : String,
    path : I64,
}

pub def Overlay.of (rect : Rect) (clip : Rect) (key : String) (path : I64) : Overlay :=
    { rect := rect, clip := clip, key := key, path := path }

pub def Overlay.rect (o : Overlay) : Rect := o.rect
pub def Overlay.clip (o : Overlay) : Rect := o.clip
pub def Overlay.key (o : Overlay) : String := o.key
pub def Overlay.path (o : Overlay) : I64 := o.path

/// A display-list entry.
pub type DisplayItem {
    draw (d : Drawn) (clip : Rect),
    chrome (c : Chrome),
    caret (o : Overlay),
    selection (o : Overlay),
    /// Begin a clip. Everything after it is clipped to `r` until the matching
    /// `pop_clip`.
    push_clip (r : Rect),
    pop_clip,
}

/// A display list, as a named type. `(List DisplayItem)` in a parameter position
/// parses as `Element DisplayItem` by the self-hosted parser, and a named wrapper
/// also reads better at every call site.
pub struct DisplayList {
    items : List DisplayItem,
}

pub def DisplayList.items (d : DisplayList) : List DisplayItem := d.items

pub def DisplayList.count (d : DisplayList) : I64 := List.length d.items

pub def DisplayList.empty : DisplayList :=
    let d : DisplayList := { items := List.empty } in d

/// The list holding `items`.
pub def display_list_of (items : List DisplayItem) : DisplayList :=
    let d : DisplayList := { items := items } in d

/// `d` moved by `(dx, dy)`.
pub def Drawn.offset (d : Drawn) (dx : F64) (dy : F64) : Drawn :=
    { bounds := Rect.offset d.bounds dx dy,
        prim := Primitive.offset d.prim dx dy,
        key := d.key, path := d.path, style := d.style }

/// `i` moved by `(dx, dy)`. A scroll region shifts its whole subtree, including
/// nested clip rectangles, so this is the one operation that composes a scroll
/// offset into a frame.
pub def DisplayItem.offset (i : DisplayItem) (dx : F64) (dy : F64) : DisplayItem :=
    match i {
        DisplayItem.draw d clip => DisplayItem.draw (Drawn.offset d dx dy) (Rect.offset clip dx dy),
        DisplayItem.chrome c =>
            DisplayItem.chrome
                (Chrome.of c.tag (Rect.offset c.rect dx dy) (Rect.offset c.clip dx dy)
                    c.key c.path c.hovered c.pressed c.focused),
        DisplayItem.caret o =>
            DisplayItem.caret (Overlay.of (Rect.offset o.rect dx dy) (Rect.offset o.clip dx dy)
                o.key o.path),
        DisplayItem.selection o =>
            DisplayItem.selection (Overlay.of (Rect.offset o.rect dx dy) (Rect.offset o.clip dx dy)
                o.key o.path),
        DisplayItem.push_clip r => DisplayItem.push_clip (Rect.offset r dx dy),
        DisplayItem.pop_clip => DisplayItem.pop_clip,
    }

/// Every item moved by `(dx, dy)`.
#[terminating]
pub def offset_items (items : List DisplayItem) (dx : F64) (dy : F64) : List DisplayItem :=
    match items {
        List.empty => List.empty,
        List.cons i rest => List.cons (DisplayItem.offset i dx dy) (offset_items rest dx dy),
    }

/// `p` scaled by `s` about the origin, for a device-pixel-ratio draw.
///
/// Layout and interaction stay in logical units; a shell that allocates a
/// `logical × density` canvas scales the primitive list once here instead of
/// changing every layout number. Text px, radii and stroke widths scale too, so a
/// 1-unit rim is a 2-pixel rim at 2x rather than a thin one.
#[terminating]
pub def Primitive.scale (p : Primitive) (s : F64) : Primitive :=
    match p {
        Primitive.fill_rect r radius c =>
            Primitive.fill_rect (scale_rect r s) (radius * s) c,
        Primitive.stroke_rect r radius w c =>
            Primitive.stroke_rect (scale_rect r s) (radius * s) (w * s) c,
        Primitive.fill_path cmds c =>
            Primitive.fill_path (List.map (fn (cmd : PathCmd) => scale_cmd cmd s) cmds) c,
        Primitive.text_run o f px text c =>
            Primitive.text_run (scale_point o s) f (px * s) text c,
        Primitive.image r handle => Primitive.image (scale_rect r s) handle,
        Primitive.push_clip r => Primitive.push_clip (scale_rect r s),
        Primitive.pop_clip => Primitive.pop_clip,
        Primitive.translate dx dy body =>
            Primitive.translate (dx * s) (dy * s)
                (List.map (fn (q : Primitive) => Primitive.scale q s) body),
    }

pub def scale_rect (r : Rect) (s : F64) : Rect :=
    { x := r.x * s, y := r.y * s, width := r.width * s, height := r.height * s }

pub def scale_point (p : Point) (s : F64) : Point :=
    let q : Point := { x := p.x * s, y := p.y * s } in q

def scale_cmd (cmd : PathCmd) (s : F64) : PathCmd :=
    match cmd {
        PathCmd.move_to p => PathCmd.move_to (scale_point p s),
        PathCmd.line_to p => PathCmd.line_to (scale_point p s),
        PathCmd.quad_to c p => PathCmd.quad_to (scale_point c s) (scale_point p s),
        PathCmd.cubic_to c1 c2 p =>
            PathCmd.cubic_to (scale_point c1 s) (scale_point c2 s) (scale_point p s),
        PathCmd.close => PathCmd.close,
    }

/// Every primitive in `ps` scaled by `s`.
#[terminating]
pub def scale_prims (ps : List Primitive) (s : F64) : List Primitive :=
    match ps {
        List.empty => List.empty,
        List.cons p rest => List.cons (Primitive.scale p s) (scale_prims rest s),
    }

pub def Drawn.scale (d : Drawn) (s : F64) : Drawn :=
    { bounds := scale_rect d.bounds s, prim := Primitive.scale d.prim s,
        key := d.key, path := d.path, style := d.style }

def scale_item (i : DisplayItem) (s : F64) : DisplayItem :=
    match i {
        DisplayItem.draw d clip =>
            DisplayItem.draw (Drawn.scale d s) (scale_rect clip s),
        DisplayItem.chrome c =>
            DisplayItem.chrome
                (Chrome.of c.tag (scale_rect c.rect s) (scale_rect c.clip s) c.key c.path
                    c.hovered c.pressed c.focused),
        DisplayItem.caret o =>
            DisplayItem.caret (Overlay.of (scale_rect o.rect s) (scale_rect o.clip s) o.key o.path),
        DisplayItem.selection o =>
            DisplayItem.selection (Overlay.of (scale_rect o.rect s) (scale_rect o.clip s) o.key o.path),
        DisplayItem.push_clip r => DisplayItem.push_clip (scale_rect r s),
        DisplayItem.pop_clip => DisplayItem.pop_clip,
    }

/// Every item's geometry scaled by `s`.
#[terminating]
pub def scale_items (items : List DisplayItem) (s : F64) : List DisplayItem :=
    match items {
        List.empty => List.empty,
        List.cons i rest => List.cons (scale_item i s) (scale_items rest s),
    }

/// The draw entries of `items`, for callers (and compatibility APIs) that only
/// paint primitives and have no theme.
#[terminating]
pub def draws_of (items : List DisplayItem) : List Drawn :=
    match items {
        List.empty => List.empty,
        List.cons i rest =>
            match i {
                DisplayItem.draw d clip => List.cons d (draws_of rest),
                _ => draws_of rest,
            },
    }

/// Whether two display lists are identical. Used by the damage diff when a shell
/// does not need a rect list.
#[terminating]
pub def same_item (a : DisplayItem) (b : DisplayItem) : Bool :=
    match a {
        DisplayItem.draw da ca =>
            match b {
                DisplayItem.draw db cb =>
                    same_drawn_entry da db && same_rect ca cb,
                _ => false,
            },
        DisplayItem.chrome ca =>
            match b {
                DisplayItem.chrome cb => same_chrome ca cb,
                _ => false,
            },
        DisplayItem.caret oa =>
            match b {
                DisplayItem.caret ob => same_overlay oa ob,
                _ => false,
            },
        DisplayItem.selection oa =>
            match b {
                DisplayItem.selection ob => same_overlay oa ob,
                _ => false,
            },
        DisplayItem.push_clip ra =>
            (match b { DisplayItem.push_clip rb => same_rect ra rb, _ => false }),
        DisplayItem.pop_clip => (match b { DisplayItem.pop_clip => true, _ => false }),
    }

pub def same_rect (a : Rect) (b : Rect) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y && F64.beq a.width b.width && F64.beq a.height b.height

def same_bool (a : Bool) (b : Bool) : Bool := if a then b else Bool.not b

def same_chrome (a : Chrome) (b : Chrome) : Bool :=
    String.beq a.tag b.tag && same_rect a.rect b.rect && same_rect a.clip b.clip
        && String.beq a.key b.key && I64.beq a.path b.path
        && same_bool a.hovered b.hovered && same_bool a.pressed b.pressed
        && same_bool a.focused b.focused

def same_overlay (a : Overlay) (b : Overlay) : Bool :=
    same_rect a.rect b.rect && same_rect a.clip b.clip
        && String.beq a.key b.key && I64.beq a.path b.path

/// Structural equality of two drawn entries (geometry and primitive), used by
/// `same_item`; kept here so the display module owns its own comparison.
#[terminating]
def same_drawn_entry (a : Drawn) (b : Drawn) : Bool :=
    same_rect a.bounds b.bounds && String.beq a.key b.key
        && I64.beq a.path b.path && same_prim a.prim b.prim

#[terminating]
def same_prim (a : Primitive) (b : Primitive) : Bool :=
    // Re-exported from `render` would be a cycle; the renderer's full comparison
    // lives there and this is the coarse structural check the display diff needs.
    // A changed primitive is always a changed drawing, so false negatives are
    // safe; false positives are impossible because every constructor compares.
    match a {
        Primitive.fill_rect ra r1 ca =>
            (match b {
                Primitive.fill_rect rb r2 cb => same_rect ra rb && F64.beq r1 r2 && same_color ca cb,
                _ => false,
            }),
        Primitive.stroke_rect ra r1 w ca =>
            (match b {
                Primitive.stroke_rect rb r2 w2 cb =>
                    same_rect ra rb && F64.beq r1 r2 && F64.beq w w2 && same_color ca cb,
                _ => false,
            }),
        Primitive.fill_path ca1 ca2 =>
            (match b {
                Primitive.fill_path cb1 cb2 => same_cmd_list ca1 cb1 && same_color ca2 cb2,
                _ => false,
            }),
        Primitive.text_run oa fa pa sa ca =>
            (match b {
                Primitive.text_run ob fb pb sb cb =>
                    F64.beq oa.x ob.x && F64.beq oa.y ob.y && I64.beq fa.id fb.id
                        && F64.beq pa pb && String.beq sa sb && same_color ca cb,
                _ => false,
            }),
        Primitive.image ra ha =>
            (match b { Primitive.image rb hb => same_rect ra rb && I64.beq ha hb, _ => false }),
        Primitive.push_clip ra =>
            (match b { Primitive.push_clip rb => same_rect ra rb, _ => false }),
        Primitive.pop_clip => (match b { Primitive.pop_clip => true, _ => false }),
        Primitive.translate xa ya ba =>
            (match b {
                Primitive.translate xb yb bb =>
                    F64.beq xa xb && F64.beq ya yb && same_prim_list ba bb,
                _ => false,
            }),
    }

#[terminating]
def same_prim_list (a : List Primitive) (b : List Primitive) : Bool :=
    match a {
        List.empty => (match b { List.empty => true, _ => false }),
        List.cons x rest =>
            match b {
                List.empty => false,
                List.cons y rest_y => same_prim x y && same_prim_list rest rest_y,
            },
    }

#[terminating]
def same_cmd_list (a : List PathCmd) (b : List PathCmd) : Bool :=
    match a {
        List.empty => (match b { List.empty => true, _ => false }),
        List.cons x rest =>
            match b {
                List.empty => false,
                List.cons y rest_y => same_cmd x y && same_cmd_list rest rest_y,
            },
    }

def same_cmd (a : PathCmd) (b : PathCmd) : Bool :=
    match a {
        PathCmd.move_to p => (match b { PathCmd.move_to q => same_point p q, _ => false }),
        PathCmd.line_to p => (match b { PathCmd.line_to q => same_point p q, _ => false }),
        PathCmd.quad_to c p =>
            (match b {
                PathCmd.quad_to d q => same_point c d && same_point p q,
                _ => false,
            }),
        PathCmd.cubic_to c1 c2 p =>
            (match b {
                PathCmd.cubic_to d1 d2 q =>
                    same_point c1 d1 && same_point c2 d2 && same_point p q,
                _ => false,
            }),
        PathCmd.close => (match b { PathCmd.close => true, _ => false }),
    }

def same_point (a : Point) (b : Point) : Bool := F64.beq a.x b.x && F64.beq a.y b.y

def same_color (a : Color) (b : Color) : Bool :=
    F64.beq a.r b.r && F64.beq a.g b.g && F64.beq a.b b.b && F64.beq a.a b.a
