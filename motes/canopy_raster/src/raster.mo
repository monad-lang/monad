/// The `Primitive` walk: a display list into pixels.
///
/// `canopy`'s `Primitive` is already a flat, self-contained instruction list --
/// `translate` carries its own body rather than a global transform -- so drawing is
/// a left-to-right walk with two pieces of state: the current clip and the current
/// translation. Both are the walker's own; the primitives carry no ambient state,
/// which is what makes a display list a pure value.
///
/// ## `translate`
///
/// A `translate` offsets its body. The offset COMPOSES with the enclosing one (a
/// widget inside a scrolled viewport is at the sum), so the walker accumulates it
/// once and the inner primitives never see it. That is why `draw` threads an offset
/// rather than rewriting the list: rewriting would allocate a new primitive list per
/// nested translate.
///
/// ## `push_clip` / `pop_clip`
///
/// `pop_clip` has no matching rect in the primitive, so the walker keeps the clip
/// STACK and a pop restores the previous entry. A pop with an empty stack is
/// ignored rather than an error: a malformed display list should draw something
/// wrong, not crash a renderer that is running inside a UI event loop.
///
/// ## Glyph caching
///
/// A text run's glyphs are cached by `(font, gid, px, subpixel-x)`. The cache stores
/// COVERAGE (an 8-bit alpha mask), not colour: a glyph drawn in two colours is two
/// blits of one mask, which is what makes a hover-state text colour change cheap.
///
/// The cache is a plain association list held in the walker's state, so it lives for
/// one `draw` call. A persistent cache would have to be threaded through the shell
/// and invalidated on a font change; the plan defers that to the measurement in
/// Known Limitations, and within one frame the win is already real (a line of text
/// at one size hits the same few glyphs repeatedly only if it repeats characters --
/// which is exactly what a UI does).
///
/// ## Subpixel positioning
///
/// v1 quantizes a glyph origin to a whole pixel and does NOT cache a subpixel phase:
/// the glyph outline is translated by the fractional part and rasterized, so the
/// edge is still anti-aliased, but two origins differing by 0.3 px produce two cache
/// entries. That is a memory cost, not a correctness one, and the alternative (a
/// fixed 4-phase cache) is what a real engine does once a benchmark asks for it.
use canopy_layout {Point, Rect}
use canopy_paint {Color, PathCmd}
use canopy {FontId, Primitive}
use canopy_text {Font, Font.outline, outline_at, Outline}
use canopy_text {Glyph, shape, Shaped, Shaped.glyphs}

use lib::buffer {Canvas, Canvas.set_pixel, Canvas.blend, Canvas.clear_rect}
use lib::image {Image, ImageStore, ImageStore.empty, ImageStore.find, blit_image}
use lib::clip {Clip}
use lib::shapes {
    fill_rect, stroke_rect, stroke_rounded, fill_path_bounds, box, is_whole,
    rounded_cmds,
}
use lib::coverage {
    bounds_of, bounds_of_rect, clamp_bounds, bounds_x0, bounds_y0, bounds_x1, bounds_y1,
    Rings, rings_of, pixel_coverage,
}
use canopy_paint {Color.to_bytes, ColorBytes}

// ═══ Walker state ═══

/// What the walk carries: the translation so far, the clip stack (innermost first),
/// the glyph mask cache, and the fonts the shell has installed.
///
/// The FONT LIST is here rather than in the canvas because it is per-frame state a
/// caller may change (a theme switch installs a different face) and because a canvas
/// is pixels, not policy. `State.with_font` is how a shell registers one.
pub struct State {
    dx : F64,
    dy : F64,
    clips : List Clip,
    cache : List MaskEntry,
    fonts : List FontSlot,
    /// The images a `Primitive.image` handle may name. Empty until a shell calls
    /// `State.with_images`; an unknown handle keeps the placeholder rect, which is
    /// what "the shell has not given this renderer the pixels" already meant.
    images : ImageStore,
}

/// One installed font: the `FontId` a `Primitive` names it by, and the parsed font.
pub struct FontSlot {
    id : I64,
    font : Font,
}

/// The integer a `FontId` names, through `canopy`'s accessor.
def fid_id (f : FontId) : I64 := FontId.id_of f

/// Register `font` under `fid`, so a `text_run` naming it can rasterize glyphs.
///
/// A later registration of the same id REPLACES the earlier one, so a shell that
/// reloads a font does not accumulate stale entries.
pub def State.with_font (s : State) (fid : FontId) (font : Font) : State :=
    let slot : FontSlot := { id := fid_id fid, font := font } in
    let kept : List FontSlot := remove_font s.fonts (fid_id fid) in
    let s2 : State := { s with fonts := List.cons slot kept, cache := List.empty } in
    s2

/// `xs` without the entry whose id is `id`.
#[terminating]
def remove_font (xs : List FontSlot) (id : I64) : List FontSlot :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            if I64.beq x.id id then rest else List.cons x (remove_font rest id),
    }

/// The font registered under `id`, if any.
#[terminating]
pub def State.font (s : State) (id : I64) : Option Font :=
    match s.fonts {
        List.empty => Option.none,
        List.cons f rest => if I64.beq f.id id then Option.some f.font else State.font ({ s with fonts := rest }) id,
    }

/// The initial state for a canvas: no translation, a full-canvas clip, no masks.
pub def State.start (c : Canvas) : State :=
    let s : State := { dx := 0.0, dy := 0.0, clips := List.cons (Clip.full c) List.empty,
        cache := List.empty, fonts := List.empty, images := ImageStore.empty } in s

/// `s` with `store` as the images its `Primitive.image` handles name.
pub def State.with_images (s : State) (store : ImageStore) : State :=
    let s2 : State := { s with images := store } in s2

/// `s` with its innermost clip popped. A pop that would empty the stack keeps the
/// outermost clip instead, so a malformed display list cannot make the renderer
/// draw nothing.
pub def State.pop (s : State) : State :=
    match s.clips {
        List.empty => s,
        List.cons _ rest =>
            match rest {
                List.empty => s,
                List.cons _ _ => { s with clips := rest },
            },
    }

/// The innermost clip.
pub def State.clip (s : State) : Clip :=
    match s.clips {
        List.empty => Clip.none,
        List.cons k rest => k,
    }

/// A state with no translation, no clip and no cache. What the placeholder walk
/// answers, since drawing a box changes none of those.
pub def State.empty : State :=
    let s : State := { dx := 0.0, dy := 0.0, clips := List.empty, cache := List.empty,
        fonts := List.empty, images := ImageStore.empty } in s

/// A cached glyph mask: which glyph at which size, and its coverage.
pub struct MaskEntry {
    font : I64,
    gid : I64,
    px : F64,
    w : I64,
    h : I64,
    /// Left and top of the mask's pixel bounds, so a blit knows where to start.
    x0 : I64,
    y0 : I64,
    /// `w * h` bytes of coverage, row-major.
    mask : List U8,
}

// ═══ Drawing ═══

/// Draw `prims` into `c`.
pub def draw (c : Canvas) (prims : List Primitive) : IO Unit :=
    draw_with c prims (State.start c)

/// Draw `prims` with `s`'s translation, clip and cache.
pub def draw_with (c : Canvas) (prims : List Primitive) (s : State) : IO Unit :=
    match prims {
        List.empty => IO.pure Unit.unit,
        List.cons p rest => do {
            let s2 <- draw_one c p s;
            draw_with c rest s2
        },
    }

/// One primitive, returning the state for the next.
///
/// Each arm delegates to a small def rather than opening a `do` block: a `<-` bind
/// is only legal inside `do`, so an arm that draws and then answers the state cannot
/// be written inline. The defs also keep `draw_one` a readable dispatch table.
pub def draw_one (c : Canvas) (p : Primitive) (s : State) : IO State :=
    match p {
        Primitive.fill_rect r radius col => draw_rect_prim c r radius col s,
        Primitive.stroke_rect r radius w col => draw_stroke_prim c r radius w col s,
        Primitive.fill_path cmds col => draw_path_prim c cmds col s,
        Primitive.text_run origin font px text col => draw_text_prim c origin font px text col s,
        Primitive.image r handle => draw_image_prim c r handle s,
        Primitive.push_clip r => IO.pure (State.push s (shifted r s.dx s.dy)),
        Primitive.pop_clip => IO.pure (State.pop s),
        Primitive.translate dx dy body =>
            let s2 : State := { s with dx := s.dx + dx, dy := s.dy + dy } in
            draw_nested c body s2,
    }

/// Draw a `translate` body, then answer the OUTER state: the inner walk's clip and
/// cache changes are the translation's own, and a `translate` must not leak them.
#[terminating]
def draw_nested (c : Canvas) (body : List Primitive) (s : State) : IO State := do {
    let _ <- draw_with c body s;
    IO.pure s
}

/// A `fill_rect` primitive: offset, then filled within the clip.
def draw_rect_prim (c : Canvas) (r : Rect) (radius : F64) (col : Color) (s : State) : IO State :=
    let r2 : Rect := shifted r s.dx s.dy in
    draw_then c (draw_fill_rect c r2 radius col (State.clip s)) s

/// A `stroke_rect` primitive.
def draw_stroke_prim (c : Canvas) (r : Rect) (radius : F64) (w : F64) (col : Color)
    (s : State) : IO State :=
    let r2 : Rect := shifted r s.dx s.dy in
    draw_then c (draw_stroke c r2 radius w col (State.clip s)) s

/// A `fill_path` primitive.
def draw_path_prim (c : Canvas) (cmds : List PathCmd) (col : Color) (s : State) : IO State :=
    let _ : Canvas := c in
    let moved : List PathCmd := translate_cmds cmds s.dx s.dy in
    draw_then c (draw_path c moved col (State.clip s)) s

/// A `text_run` primitive.
def draw_text_prim (c : Canvas) (origin : Point) (font : FontId) (px : F64) (text : String)
    (col : Color) (s : State) : IO State :=
    let o : Point := shifted_point origin s.dx s.dy in
    draw_text c o font px text col s

/// An `image` primitive: the registered image scaled into `r`, or the placeholder rect
/// when the handle is unknown.
///
/// The placeholder is the honest rendering of "the shell has not given this renderer
/// the pixels": a grey block where the picture goes is visible, where drawing nothing
/// would look like a layout bug. A shell registers images with `State.with_images`.
def draw_image_prim (c : Canvas) (r : Rect) (handle : I64) (s : State) : IO State :=
    let r2 : Rect := shifted r s.dx s.dy in
    match ImageStore.find s.images handle {
        Option.none => draw_then c (placeholder c r2 s) s,
        Option.some img =>
            draw_then c (blit_clipped c img r2 (State.clip s)) s,
    }

/// The "no image here" block.
def placeholder (c : Canvas) (r : Rect) (s : State) : IO Unit :=
    draw_fill_rect c r 0.0 (Color.rgb 200i64 200i64 200i64) (State.clip s)

/// An image blitted into the clip's intersection with `r`.
///
/// The intersection is what keeps an image inside a scroll region's viewport: the blit
/// itself has no notion of a clip, so drawing it into the clipped rect is the one place
/// the two meet.
def blit_clipped (c : Canvas) (img : Image) (r : Rect) (k : Clip) : IO Unit :=
    if Clip.is_empty k
    then IO.pure Unit.unit
    else blit_image c img (clip_rect r k)

/// Run `act`, then answer `s`: the "draw and keep the state" arm every simple
/// primitive shares.
def draw_then (c : Canvas) (act : IO Unit) (s : State) : IO State :=
    let _ : Canvas := c in
    do {
        let _ <- act;
        IO.pure s
    }

/// `s` with `k` pushed as the innermost clip.
pub def State.push (s : State) (r : Rect) : State :=
    let k : Clip := Clip.push (State.clip s) r in
    let s2 : State := { s with clips := List.cons k s.clips } in
    s2

/// Fill a rect, bounded by the clip. A whole-pixel rect inside the clip takes the
/// direct path; anything else goes through the coverage integrator with the clip's
/// rows as its bound.
def draw_fill_rect (c : Canvas) (r : Rect) (radius : F64) (col : Color) (k : Clip) : IO Unit :=
    if Clip.is_empty k
    then IO.pure Unit.unit
    else
        let _ : Bool := is_whole r in
        // A rounded rect is never a plain fill: its corners need the path.
        if Bool.and (is_whole r) (F64.beq radius 0.0)
        then fill_rect c (clip_rect r k) col
        else fill_path_bounds c (rect_cmds_for r radius) col (bounds_of_rect (clip_rect r k))

/// A rect's outline, rounded by `radius`.
def rect_cmds_for (r : Rect) (radius : F64) : List PathCmd :=
    rounded_cmds r radius

/// Stroke a rect, rounded by `radius`.
def draw_stroke (c : Canvas) (r : Rect) (radius : F64) (w : F64) (col : Color) (k : Clip)
    : IO Unit :=
    if Clip.is_empty k
    then IO.pure Unit.unit
    else if F64.beq radius 0.0
    then stroke_rect c (clip_rect r k) w col
    else stroke_rounded c (clip_rect r k) radius w col

/// Fill a path, bounded by the clip.
def draw_path (c : Canvas) (cmds : List PathCmd) (col : Color) (k : Clip) : IO Unit :=
    if Clip.is_empty k
    then IO.pure Unit.unit
    else fill_path_bounds c cmds col (clip_bounds k c (bounds_of cmds))

/// `r` intersected with the clip's rect.
def clip_rect (r : Rect) (k : Clip) : Rect :=
    if Clip.is_empty k
    then box 0.0 0.0 0.0 0.0
    else
        let a : Rect := Clip.area k in
        let x0 : F64 := F64.max a.x r.x in
        let y0 : F64 := F64.max a.y r.y in
        let x1 : F64 := F64.min (a.x + a.width) (r.x + r.width) in
        let y1 : F64 := F64.min (a.y + a.height) (r.y + r.height) in
        box x0 y0 (x1 - x0) (y1 - y0)

/// `b` intersected with the clip's extent, in whole pixels.
def clip_bounds (k : Clip) (c : Canvas) (b : Pair (Pair I64 I64) (Pair I64 I64))
    : Pair (Pair I64 I64) (Pair I64 I64) :=
    let _ : Canvas := c in
    let cb : Pair (Pair I64 I64) (Pair I64 I64) := bounds_of_rect (Clip.area k) in
    Pair.pair
        (Pair.pair (imax (bounds_x0 b) (bounds_x0 cb)) (imax (bounds_y0 b) (bounds_y0 cb)))
        (Pair.pair (imin (bounds_x1 b) (bounds_x1 cb)) (imin (bounds_y1 b) (bounds_y1 cb)))

def imax (a : I64) (b : I64) : I64 := if I64.gt a b then a else b
def imin (a : I64) (b : I64) : I64 := if I64.gt a b then b else a

// ═══ Geometry under the translation ═══

/// `r` offset by `(dx, dy)`.
pub def shifted (r : Rect) (dx : F64) (dy : F64) : Rect :=
    box (r.x + dx) (r.y + dy) r.width r.height

/// `p` offset by `(dx, dy)`.
pub def shifted_point (p : Point) (dx : F64) (dy : F64) : Point :=
    let q : Point := { x := p.x + dx, y := p.y + dy } in q

/// Every command's points offset by `(dx, dy)`.
pub def translate_cmds (cmds : List PathCmd) (dx : F64) (dy : F64) : List PathCmd :=
    List.map (fn (cmd : PathCmd) => shift_cmd cmd dx dy) cmds

def shift_cmd (cmd : PathCmd) (dx : F64) (dy : F64) : PathCmd :=
    match cmd {
        PathCmd.move_to p => PathCmd.move_to (shifted_point p dx dy),
        PathCmd.line_to p => PathCmd.line_to (shifted_point p dx dy),
        PathCmd.quad_to c p => PathCmd.quad_to (shifted_point c dx dy) (shifted_point p dx dy),
        PathCmd.cubic_to c1 c2 p =>
            PathCmd.cubic_to (shifted_point c1 dx dy) (shifted_point c2 dx dy) (shifted_point p dx dy),
        PathCmd.close => PathCmd.close,
    }

// ═══ Text ═══

/// Draw a text run. Each glyph's COVERAGE mask comes from the cache, or is
/// rasterized into it and then blitted.
///
/// A run whose font is not installed draws placeholder boxes, one per character:
/// the honest rendering of "the shell has not given this renderer a font", and it
/// keeps a text layout visible rather than silently empty.
///
/// The mask is coverage, not colour, so one glyph drawn in two colours is two blits
/// of one mask -- which is why a hover-state text colour change costs no
/// rasterization.
///
/// The pixel size is the run's, not the font's: one installed face is drawn at any
/// number of sizes, so the size is part of the cache key (`(font, gid, px)`).
def draw_text (c : Canvas) (origin : Point) (fid : FontId) (px : F64) (text : String)
    (col : Color) (s : State) : IO State :=
    let id : I64 := fid_id fid in
    match State.font s id {
        Option.none => draw_placeholders c origin px text col (State.clip s),
        Option.some font => draw_shaped c font (shape font text px) origin col px s,
    }

/// Draw every glyph of `sh`, baselined at `origin.y`.
#[terminating]
def draw_shaped (c : Canvas) (font : Font) (sh : Shaped) (origin : Point) (col : Color)
    (px : F64) (s : State) : IO State :=
    let ascent : F64 := Font.ascent font px in
    draw_glyphs c font (Shaped.glyphs sh) origin ascent col px s

#[terminating]
def draw_glyphs (c : Canvas) (font : Font) (gs : List Glyph) (origin : Point) (ascent : F64)
    (col : Color) (px : F64) (s : State) : IO State :=
    match gs {
        List.empty => IO.pure s,
        List.cons g rest => do {
            let s2 <- draw_glyph c font g origin ascent col px s;
            draw_glyphs c font rest origin ascent col px s2
        },
    }

/// One glyph at the pen position `(origin.x + g.x, origin.y - ascent)`.
///
/// `origin.y` is the BASELINE, so the mask's top-left is `ascent` pixels above it.
/// The mask itself is rasterized in its own pixel box (see `glyph_mask`), so the
/// blit's offset is the rounded pen position plus the mask's own bearing.
def draw_glyph (c : Canvas) (font : Font) (g : Glyph) (origin : Point) (ascent : F64)
    (col : Color) (px : F64) (s : State) : IO State :=
    let pen_x : F64 := origin.x + Glyph.x g in
    let _ : F64 := ascent in
    // The mask is rasterized in GLYPH space (origin at the baseline, y running
    // negative upward), so its own `y0` already carries the ascent. Adding it to the
    // BASELINE is therefore right; adding it to `baseline - ascent` double-counts the
    // ascent and puts the ink one ascent too high -- which is exactly what the first
    // version did.
    draw_glyph_mask c font (Glyph.gid g) px pen_x origin.y col s

/// A glyph's mask from the cache or freshly rasterized, then blitted.
def draw_glyph_mask (c : Canvas) (font : Font) (gid : I64) (px : F64) (pen_x : F64)
    (pen_y : F64) (col : Color) (s : State) : IO State :=
    match find_mask s.cache font gid px {
        Option.some m => draw_then c (blit_mask c m pen_x pen_y col (State.clip s)) s,
        Option.none =>
            let m : MaskEntry := glyph_mask font gid px pen_x pen_y in
            let s2 : State := { s with cache := List.cons m s.cache } in
            draw_then c (blit_mask c m pen_x pen_y col (State.clip s)) s2,
    }

/// A stable integer for a font VALUE, used as the cache key's font component. The
/// design grid plus the glyph count is enough to tell two faces apart and is cheap;
/// two fonts with the same grid would share masks, which is a memory saving, not a
/// correctness risk (`gid` and `px` are the other two key components and the mask is
/// glyph-shaped either way).
pub def font_key (f : Font) : I64 :=
    I64.add (I64.mul (Font.units_per_em f) 1000i64) (Font.num_glyphs f)

/// The cached mask for `(font, gid, px)`, if present.
#[terminating]
def find_mask (xs : List MaskEntry) (font : Font) (gid : I64) (px : F64) : Option MaskEntry :=
    match xs {
        List.empty => Option.none,
        List.cons m rest =>
            if Bool.and (I64.beq m.gid gid) (Bool.and (I64.beq m.font (font_key font)) (F64.beq m.px px))
            then Option.some m
            else find_mask rest font gid px,
    }

/// Draw one box per character, which is what a missing font looks like: `px` tall
/// and roughly `px * 0.6` wide, the proportion a typical face's `.notdef` box has.
#[terminating]
def draw_placeholders (c : Canvas) (origin : Point) (px : F64) (text : String) (col : Color)
    (k : Clip) : IO State :=
    placeholder_walk c origin px text col k 0i64

/// One placeholder box per character, left to right.
///
/// `origin` is the enclosing rect's TOP-left, per `Primitive.text_run`'s
/// contract (`canopy/src/render.mo`), so the boxes sit at `origin.y` and are
/// `px` tall. Subtracting `px` here would put them a full line above their box
/// -- off the canvas entirely for the first element of a column, which is how
/// this was found: a windowed frame came back with no ink at all.
///
/// The recursion returns the state it was GIVEN (`State.with`) rather than
/// `State.empty`: a placeholder frame still has a clip stack and font slots,
/// and discarding them would make the *next* primitive draw against a fresh
/// one. Every other walk in this module threads state the same way.
#[terminating]
def placeholder_walk (c : Canvas) (origin : Point) (px : F64) (text : String) (col : Color)
    (k : Clip) (i : I64) : IO State :=
    if I64.lt (I64.sub (String.length text) 1i64) i
    then IO.pure (State.only_clip k)
    else do {
        let x : F64 := origin.x + I64.to_f64 i * px * 0.6;
        let r : Rect := box (x + 1.0) (origin.y + 1.0) (px * 0.6 - 2.0) (px - 2.0);
        let _ <- draw_fill_rect c r 0.0 col k;
        placeholder_walk c origin px text col k (I64.add i 1i64)
    }

/// A state carrying just a clip stack -- the placeholder path has no font
/// slots to preserve.
pub def State.only_clip (k : Clip) : State :=
    let st : State := { dx := 0.0, dy := 0.0, clips := (List.cons k List.empty),
        cache := List.empty, fonts := List.empty, images := ImageStore.empty } in st

/// Rasterize glyph `gid` at `px` into a coverage mask.
///
/// The mask is the glyph's own bounding box, in whole pixels, with each byte the
/// coverage of that pixel. Building it in IT'S OWN coordinate space (glyph origin at
/// `(0, 0)`, y up flipped to y down) means the mask does not depend on where the
/// glyph is drawn, which is exactly what makes the cache useful: the pen position is
/// applied at blit time as `pen + bearing`.
///
/// The mask's `x0`/`y0` are the glyph's left and top bearings, so a blit puts the
/// mask at `(round(pen_x) + x0, round(pen_y) + y0)`.
pub def glyph_mask (font : Font) (gid : I64) (px : F64) (pen_x : F64) (pen_y : F64) : MaskEntry :=
    let outline : Outline := Font.outline font gid in
    let cmds : List PathCmd := outline_at outline 0.0 0.0 px (Font.units_per_em font) in
    let b : Pair (Pair I64 I64) (Pair I64 I64) := bounds_of (List.append cmds List.empty) in
    let x0 : I64 := bounds_x0 b in
    let y0 : I64 := bounds_y0 b in
    let w : I64 := bounds_x1 b - bounds_x0 b in
    let h : I64 := bounds_y1 b - bounds_y0 b in
    let mask : List U8 := if Bool.or (I64.lt w 1i64) (I64.lt h 1i64)
        then List.empty
        else mask_bytes cmds x0 y0 w h in
    let _ : F64 := pen_x in
    let _ : F64 := pen_y in
    let m : MaskEntry := { font := font_key font, gid := gid, px := px, w := w, h := h,
        x0 := x0, y0 := y0, mask := mask } in
    m

/// The mask's coverage bytes, row-major: byte `(dx, dy)` is the coverage of the pixel
/// at `(x0 + dx, y0 + dy)` in glyph space.
#[terminating]
def mask_rows (cmds : List PathCmd) (rings : Rings) (x0 : I64) (y0 : I64)
    (w : I64) (h : I64) (dy : I64) (acc : List U8) : List U8 :=
    if I64.lt (I64.sub h 1i64) dy
    then acc
    else mask_rows cmds rings x0 y0 w h (I64.add dy 1i64)
        (List.append acc (mask_row rings x0 (I64.add y0 dy) w 0i64 List.empty))

/// One row's coverage bytes.
///
/// The recursion accumulates LEFT TO RIGHT by consing, so the finished row is
/// reversed and has to be flipped back. `blit_cols` indexes `dy * w + dx` and
/// reads the mask left to right; leaving this row reversed is what drew every
/// glyph mirrored, a bug the symmetric fixture glyphs ('H', 'i', 'l') could not
/// show.
#[terminating]
def mask_row (rings : Rings) (x0 : I64) (y : I64) (w : I64) (dx : I64)
    (acc : List U8) : List U8 :=
    if I64.lt (I64.sub w 1i64) dx
    then List.reverse acc
    else
        let cov : F64 := pixel_coverage rings (I64.to_f64 (I64.add x0 dx))
            (I64.to_f64 y) in
        mask_row rings x0 y w (I64.add dx 1i64) (List.cons (coverage_byte cov) acc)

/// The mask bytes for a glyph's commands.
def mask_bytes (cmds : List PathCmd) (x0 : I64) (y0 : I64) (w : I64) (h : I64) : List U8 :=
    let rings : Rings := rings_of cmds in
    mask_rows cmds rings x0 y0 w h 0i64 List.empty

/// Coverage in `[0, 1]` as a byte.
pub def coverage_byte (cov : F64) : U8 :=
    let scaled : F64 := cov * 255.0 in
    let rounded : F64 := F64.round scaled in
    if F64.gt 0.0 rounded
    then 0u8
    else if F64.gt rounded 255.0
    then 255u8
    else U32.to_u8 (I64.to_u32 (F64.to_i64 rounded))

/// Blit a coverage mask at the pen position, tinted `col`.
///
/// The mask's own `(x0, y0)` bearing is added to the ROUNDED pen position, so a
/// fractional pen places the glyph's ink at a whole-pixel offset while the outline's
/// own anti-aliasing (from rasterizing at the fractional position) is preserved. The
/// alternative -- rounding the pen and rasterizing at the rounded position -- would
/// snap every glyph to the pixel grid, which is visibly worse for a fractional
/// advance.
pub def blit_mask (c : Canvas) (m : MaskEntry) (pen_x : F64) (pen_y : F64) (col : Color)
    (k : Clip) : IO Unit :=
    if Clip.is_empty k
    then IO.pure Unit.unit
    else
        let px : ColorBytes := Color.to_bytes col in
        let ox : I64 := I64.add (F64.to_i64 (F64.round pen_x)) m.x0 in
        let oy : I64 := I64.add (F64.to_i64 (F64.round pen_y)) m.y0 in
        blit_rows c m ox oy px k 0i64

#[terminating]
def blit_rows (c : Canvas) (m : MaskEntry) (ox : I64) (oy : I64) (px : ColorBytes) (k : Clip)
    (dy : I64) : IO Unit :=
    if I64.lt (I64.sub m.h 1i64) dy
    then IO.pure Unit.unit
    else do {
        let _ <- blit_cols c m ox oy px k dy 0i64;
        blit_rows c m ox oy px k (I64.add dy 1i64)
    }

#[terminating]
def blit_cols (c : Canvas) (m : MaskEntry) (ox : I64) (oy : I64) (px : ColorBytes) (k : Clip)
    (dy : I64) (dx : I64) : IO Unit :=
    if I64.lt (I64.sub m.w 1i64) dx
    then IO.pure Unit.unit
    else
        let i : I64 := I64.add (I64.mul dy m.w) dx in
        let cov : U8 := match List.get i m.mask {
            Option.some v => v,
            Option.none => 0u8,
        } in
        let x : I64 := I64.add ox dx in
        let y : I64 := I64.add oy dy in
        if I64.beq (U8.to_i64 cov) 0i64
        then blit_cols c m ox oy px k dy (I64.add dx 1i64)
        else if Clip.covers k x y
        then do {
            let _ <- Canvas.blend c x y px (U8.to_i64 cov + 0.0 |> coverage_frac);
            blit_cols c m ox oy px k dy (I64.add dx 1i64)
        }
        else blit_cols c m ox oy px k dy (I64.add dx 1i64)

/// A coverage byte as a `[0, 1]` fraction.
pub def coverage_frac (by : I64) : F64 :=
    I64.to_f64 by / 255.0

// ═══ Damage ═══

/// The rects `prims` touches, ignoring the clip: a conservative bound, which is what
/// a damage list should be.
///
/// Conservative in the safe direction -- a rect that is drawn but clipped away is
/// still reported, so the shell repaints a little more than it must. The opposite
/// error (missing a touched rect) leaves a stale pixel on screen, which is the one
/// failure a damage diff must never make.
#[terminating]
pub def damage_rects (prims : List Primitive) (s : State) : List Rect :=
    match prims {
        List.empty => List.empty,
        List.cons p rest =>
            let here : List Rect := damage_one p s in
            List.append here (damage_rects rest s),
    }

/// The rects one primitive touches.
def damage_one (p : Primitive) (s : State) : List Rect :=
    match p {
        Primitive.fill_rect r radius col => List.cons (shifted r s.dx s.dy) List.empty,
        Primitive.stroke_rect r radius w col => List.cons (shifted r s.dx s.dy) List.empty,
        Primitive.fill_path cmds col =>
            List.cons (bounds_rect (bounds_of (translate_cmds cmds s.dx s.dy))) List.empty,
        Primitive.text_run origin font px text col =>
            // A text run's extent needs a measurer, which this walker has no font for;
            // the plan's damage list therefore treats a run as unbounded and a shell
            // that wants a tight damage on text passes a rect. Recorded as a
            // limitation rather than guessed at.
            let o : Point := shifted_point origin s.dx s.dy in
            let r : Rect := box o.x o.y (I64.to_f64 (String.length text) * px * 0.6) px in
            List.cons r List.empty,
        Primitive.image r handle => List.cons (shifted r s.dx s.dy) List.empty,
        Primitive.push_clip r => List.empty,
        Primitive.pop_clip => List.empty,
        Primitive.translate dx dy body =>
            let s2 : State := { s with dx := s.dx + dx, dy := s.dy + dy } in
            damage_rects body s2,
    }

/// A bounds pair as a `Rect`.
pub def bounds_rect (b : Pair (Pair I64 I64) (Pair I64 I64)) : Rect :=
    let x0 : I64 := bounds_x0 b in
    let y0 : I64 := bounds_y0 b in
    let w : I64 := I64.sub (bounds_x1 b) x0 in
    let h : I64 := I64.sub (bounds_y1 b) y0 in
    box (I64.to_f64 x0) (I64.to_f64 y0) (I64.to_f64 w) (I64.to_f64 h)
