/// `glyf`/`loca`: a glyph's outline, as contours of points.
///
/// A TrueType outline is a list of contours, each a closed loop of on- and
/// off-curve points. Quadratic off-curve points imply a curve between their
/// neighbours, so this module returns POINTS and lets `lib::paths` decide how to
/// emit them as a `PathCmd` -- keeping the quadratic-to-cubic/line decision in
/// one place, where the renderer's needs are known.
///
/// Two glyph forms exist and both are handled:
///
///   * **Simple** (`numberOfContours >= 0`): `endPtsOfContours`, a byte-code
///     instruction block that is skipped, a run-length-compressed flag array, and
///     then x and y coordinate DELTAS, each encoded short/long/same per point.
///   * **Composite** (`numberOfContours == -1`): a list of
///     `(glyphIndex, transform, offset)` records, each naming another glyph. A
///     composite may reference a composite, so decoding recurses; `depth` bounds
///     it, because a font is untrusted input and a self-referential component
///     must not become an infinite loop.
///
/// Coordinates are kept in FONT UNITS as `I64`. That matters: a glyph's shape is
/// exact at that scale, so a scaling mistake shows up in one place (`paths.mo`)
/// rather than being baked into every point.
///
/// Not handled: `ARGS_ARE_XY_VALUES` being clear (point MATCHING, where the
/// component is positioned so two points coincide -- no font in the DejaVu or
/// Nunito families uses it, and honouring it needs the parent's points, which is
/// a different decode order). Such a component is skipped rather than misplaced.
use lib::bytes {Bytes}
use lib::metrics {Metrics}

/// One outline point, in font units. `on` is the on-curve flag from the glyph's
/// flag array: an off-curve point is a quadratic control point.
pub struct OutlinePoint {
    x : I64,
    y : I64,
    on : Bool,
}

/// A point at `x`, `y`, on- or off-curve. The constructor `lib::paths` needs to
/// build an implied midpoint without a struct literal in argument position.
pub def OutlinePoint.mk_point (x : I64) (y : I64) (on : Bool) : OutlinePoint :=
    let p : OutlinePoint := { x := x, y := y, on := on } in p

/// A glyph's outline: one entry per contour, each a closed loop of points.
/// `Outline.empty` is an empty glyph (`space`) and also what an undecodable one
/// yields, so a caller never has to distinguish "no outline" from "bad outline".
pub struct Outline {
    contours : List (List OutlinePoint),
}

/// The glyph's contours.
pub def Outline.contours (o : Outline) : List (List OutlinePoint) := o.contours

/// Every point of every contour, in order -- what a "does this glyph have any
/// ink at all" test wants.
#[terminating]
pub def Outline.points (o : Outline) : List OutlinePoint := points_of o.contours

#[terminating]
def points_of (cs : List (List OutlinePoint)) : List OutlinePoint :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.append c (points_of rest),
    }

/// No contours, hence nothing to draw.
pub def Outline.empty : Outline := { contours := List.empty }

// ═══ Decoding ═══

/// How deep a component chain may nest. Four is enough for a real font (an
/// accented glyph over a base letter over a precomposed form) and small enough
/// that a cyclic font fails fast.
def max_depth : I64 := 4i64

/// The outline of glyph `gid`.
pub def Glyf.glyph_outline (b : Bytes) (m : Metrics) (gid : I64) : Outline :=
    glyph_outline_at b m gid 0i64

/// `gid`'s outline, with component nesting bounded by `depth`.
pub def glyph_outline_at (b : Bytes) (m : Metrics) (gid : I64) (depth : I64) : Outline :=
    let range : Pair I64 I64 := Metrics.glyph_range m b gid in
    match range {
        Pair.pair lo hi =>
            // An empty range is a glyph with no outline (`space`), which is what
            // `loca` says by pointing two consecutive entries at one offset.
            if I64.beq lo hi
            then Outline.empty
            else
                let n_contours : I64 := Bytes.i16 b lo in
                if I64.beq n_contours (0 - 1i64)
                then Glyf.composite_outline b m lo hi depth
                else if I64.lt n_contours 0i64
                then Outline.empty
                else Glyf.simple_outline b lo hi n_contours
    }

// ─── Simple glyphs ───

/// A simple glyph: contours from the flag and coordinate arrays.
pub def Glyf.simple_outline (b : Bytes) (lo : I64) (hi : I64) (n_contours : I64) : Outline :=
    let end_base : I64 := I64.add lo 10i64 in
    let ends : List I64 := end_points b end_base n_contours 0i64 List.empty in
    let n_points : I64 := point_count ends in
    if I64.lt n_points 1i64
    then Outline.empty
    else
        let after_ends : I64 := I64.add end_base (I64.mul n_contours 2i64) in
        let instr_len : I64 := Bytes.u16 b after_ends in
        let flags_base : I64 := I64.add (I64.add after_ends 2i64) instr_len in
        let flag_bytes : Pair (List I64) I64 := flags b flags_base n_points List.empty in
        match flag_bytes {
            Pair.pair fs after_flags =>
                if I64.lt hi after_flags
                then Outline.empty
                else
                    let xs : Pair (List I64) I64 := deltas b after_flags fs 0x02i64 0x10i64 0i64 List.empty in
                    match xs {
                        Pair.pair xvals after_x =>
                            let ys : Pair (List I64) I64 := deltas b after_x fs 0x04i64 0x20i64 0i64 List.empty in
                            match ys {
                                Pair.pair yvals _ =>
                                    let pts : List OutlinePoint := zip_points xvals yvals fs in
                                    { contours := split_contours ends pts },
                            },
                    },
        }

/// The `endPtsOfContours` array.
#[terminating]
def end_points (b : Bytes) (base : I64) (n : I64) (i : I64) (acc : List I64) : List I64 :=
    if I64.lt (I64.sub n 1i64) i
    then List.reverse acc
    else end_points b base n (I64.add i 1i64)
        (List.cons (Bytes.u16 b (I64.add base (I64.mul i 2i64))) acc)

/// The point count from the last contour end, or 0 for no contours.
def point_count (ends : List I64) : I64 :=
    match List.reverse ends {
        List.empty => 0i64,
        List.cons last _ => I64.add last 1i64,
    }

/// The flag array, expanded. A flag byte with `REPEAT` (0x08) set is followed by
/// a count byte saying how many ADDITIONAL points share it, so one byte can cover
/// a whole contour. `n` bounds the expansion: a corrupt repeat count cannot make
/// the list longer than the glyph's point count.
#[terminating]
def flags (b : Bytes) (at : I64) (n : I64) (acc : List I64) : Pair (List I64) I64 :=
    let have : I64 := List.length acc in
    if I64.lt (I64.sub n 1i64) have
    then Pair.pair (List.reverse acc) at
    else
        let f : I64 := U8.to_i64 (Bytes.at b at) in
        let next : I64 := I64.add at 1i64 in
        if I64.beq (I64.and f 0x08i64) 0x08i64
        then
            let repeat : I64 := U8.to_i64 (Bytes.at b next) in
            // `repeat` counts ADDITIONAL points sharing this flag, so the run is
            // `repeat + 1` long -- clamped to the points still needed.
            let room : I64 := I64.sub n have in
            let take : I64 := if I64.lt room (I64.add repeat 1i64) then room else I64.add repeat 1i64 in
            flags b (I64.add next 1i64) n (repeat_flag f take acc)
        else flags b next n (List.cons f acc)

/// `f` repeated `take` times onto `acc`.
#[terminating]
def repeat_flag (f : I64) (take : I64) (acc : List I64) : List I64 :=
    if I64.lt take 1i64
    then acc
    else repeat_flag f (I64.sub take 1i64) (List.cons f acc)

/// The coordinate array for one axis, as ABSOLUTE values. Three encodings per
/// point: `short` (one byte, sign from `same`), `same` (no bytes, the previous
/// value repeats) and otherwise a signed 16-bit delta. Each is a DELTA from the
/// previous point, so the accumulator is the running absolute value.
#[terminating]
def deltas (b : Bytes) (at : I64) (fs : List I64) (short_bit : I64) (same_bit : I64) (prev : I64)
    (acc : List I64) : Pair (List I64) I64 :=
    match fs {
        List.empty => Pair.pair (List.reverse acc) at,
        List.cons f rest =>
            let is_short : Bool := I64.beq (I64.and f short_bit) short_bit in
            let is_same : Bool := I64.beq (I64.and f same_bit) same_bit in
            if is_short
            then
                let mag : I64 := U8.to_i64 (Bytes.at b at) in
                let delta : I64 := if is_same then mag else I64.sub 0i64 mag in
                let next : I64 := I64.add prev delta in
                deltas b (I64.add at 1i64) rest short_bit same_bit next (List.cons next acc)
            else if is_same
            then deltas b at rest short_bit same_bit prev (List.cons prev acc)
            else
                let next : I64 := I64.add prev (Bytes.i16 b at) in
                deltas b (I64.add at 2i64) rest short_bit same_bit next (List.cons next acc)
    }

/// The x, y and flag lists zipped into points. All three come from the same
/// point count, so the shortest ends the walk.
#[terminating]
def zip_points (xs : List I64) (ys : List I64) (fs : List I64) : List OutlinePoint :=
    match xs {
        List.empty => List.empty,
        List.cons x rest_x =>
            match ys {
                List.empty => List.empty,
                List.cons y rest_y =>
                    match fs {
                        List.empty => List.empty,
                        List.cons f rest_f =>
                            let p : OutlinePoint := { x := x, y := y, on := I64.beq (I64.and f 0x01i64) 0x01i64 } in
                            List.cons p (zip_points rest_x rest_y rest_f),
                    },
            },
    }

/// Group the flat point list into contours at the `endPtsOfContours` boundaries.
#[terminating]
def split_contours (ends : List I64) (pts : List OutlinePoint) : List (List OutlinePoint) :=
    split_contours_go ends pts 0i64 List.empty List.empty

/// `cur` collects the contour in progress (reversed); `acc` the finished ones.
/// Two walks: while the point index has not passed this contour's end, extend
/// `cur`; otherwise close it and start the next.
#[terminating]
def split_contours_go (ends : List I64) (pts : List OutlinePoint) (i : I64)
    (cur : List OutlinePoint) (acc : List (List OutlinePoint)) : List (List OutlinePoint) :=
    match pts {
        List.empty => List.reverse (push_contour cur acc),
        List.cons p rest =>
            match ends {
                List.empty => List.reverse (push_contour (List.cons p cur) acc),
                List.cons end_ rest_ends =>
                    if I64.lt end_ i
                    then split_contours_go rest_ends pts i cur acc
                    else
                        let cur2 : List OutlinePoint := List.cons p cur in
                        if I64.beq end_ i
                        then split_contours_go rest_ends rest (I64.add i 1i64) List.empty (push_contour cur2 acc)
                        else split_contours_go ends rest (I64.add i 1i64) cur2 acc,
            },
    }

/// Close the contour in progress onto the finished list, reversing it. An empty
/// `cur` adds nothing, so a trailing boundary does not produce an empty contour.
def push_contour (cur : List OutlinePoint) (acc : List (List OutlinePoint)) : List (List OutlinePoint) :=
    match cur {
        List.empty => acc,
        List.cons _ _ => List.cons (List.reverse cur) acc,
    }

// ─── Composite glyphs ───

/// A composite glyph: decode each component and place its points.
///
/// The component records follow the 10-byte header. Each is
/// `flags: u16, glyphIndex: u16, args`, where the args are two bytes (or two
/// words, if `ARG_1_AND_2_ARE_WORDS` is set) of either an x/y offset or two point
/// numbers. Scale follows as `F2Dot14` (one value, two, or four for a 2x2).
pub def Glyf.composite_outline (b : Bytes) (m : Metrics) (lo : I64) (hi : I64) (depth : I64)
    : Outline :=
    if I64.lt max_depth depth
    then Outline.empty
    else
        let comps : List GlyphComponent := components b (I64.add lo 10i64) hi 0i64 List.empty in
        { contours := place_components b m comps (I64.add depth 1i64) List.empty }

/// One composite-glyph component record: which glyph, how far it moves, and its 2x2 transform in
/// `F2Dot14` units (16384 is 1.0). Identity is stored as `(16384, 0, 0, 16384)` so scaling is a
/// multiply rather than a branch.
///
/// Named `GlyphComponent`, not `Component`, because `css::value` declares a `Component` (a CSS
/// token) and both motes load into one program for every consumer that draws a styled page. Two
/// `pub` declarations of one bare name at whole-program scope is a codegen-time ambiguity
/// ("declared in css::value, canopy_text::glyf -- add an explicit use"), so the name is made
/// unambiguous at its declaration instead of forcing every importer to qualify it.
pub struct GlyphComponent {
    gid : I64,
    dx : I64,
    dy : I64,
    a : I64,
    bb : I64,
    c : I64,
    d : I64,
}

/// Read component records until one lacks `MORE_COMPONENTS`.
#[terminating]
def components (b : Bytes) (at : I64) (hi : I64) (depth : I64) (acc : List GlyphComponent)
    : List GlyphComponent :=
    if Bool.or (I64.lt hi at) (I64.lt 16i64 depth)
    then List.reverse acc
    else
        let flags : I64 := Bytes.u16 b at in
        let gid : I64 := Bytes.u16 b (I64.add at 2i64) in
        let wide : Bool := I64.beq (I64.and flags 0x0001i64) 0x0001i64 in
        let xy : Bool := I64.beq (I64.and flags 0x0002i64) 0x0002i64 in
        let args_at : I64 := I64.add at 4i64 in
        let args_len : I64 := if wide then 4i64 else 2i64 in
        let after_args : I64 := I64.add args_at args_len in
        // Offset or point numbers. OutlinePoint matching is out of scope (see the module
        // doc), which `xy` distinguishes: without it the args are point indices
        // and the component cannot be placed here, so the offset stays zero and
        // the component is drawn unshifted rather than misplaced.
        let dx : I64 := if xy then arg_first b args_at wide else 0i64 in
        let dy : I64 := if xy then arg_second b args_at wide else 0i64 in
        let scaled : Bool := I64.beq (I64.and flags 0x0008i64) 0x0008i64 in
        let scaled_xy : Bool := I64.beq (I64.and flags 0x0040i64) 0x0040i64 in
        let matrix : Bool := I64.beq (I64.and flags 0x0080i64) 0x0080i64 in
        let t : Transform := read_transform b after_args scaled scaled_xy matrix in
        let comp : GlyphComponent :=
            { gid := gid, dx := dx, dy := dy,
                a := t.a, bb := t.bb, c := t.c, d := t.d } in
        let placed : GlyphComponent := if xy then comp else { comp with dx := 0i64, dy := 0i64 } in
        if I64.beq (I64.and flags 0x0020i64) 0x0020i64
        then components b t.after hi (I64.add depth 1i64) (List.cons placed acc)
        else List.reverse (List.cons placed acc)

/// A component's 2x2 transform plus the offset just past it, so the record walk
/// and the parse agree on where the next record begins without a separate length
/// calculation. A `struct` because it is monomorphic with named fields, which is
/// what the style rule prefers over a one-constructor `type`.
pub struct Transform {
    a : I64,
    bb : I64,
    c : I64,
    d : I64,
    after : I64,
}

/// The transform, from `F2Dot14` values: one for a uniform scale, two for an
/// x/y scale, four for a full 2x2. `F2Dot14` is a fixed-point 1.14, so 16384 is
/// 1.0 and the arithmetic below stays in integers -- the placement multiply
/// divides by 16384 once, at the end.
def read_transform (b : Bytes) (at : I64) (scaled : Bool) (scaled_xy : Bool) (matrix : Bool)
    : Transform :=
    if matrix
    then
        let t : Transform :=
            { a := Bytes.i16 b at, bb := Bytes.i16 b (I64.add at 2i64),
                c := Bytes.i16 b (I64.add at 4i64), d := Bytes.i16 b (I64.add at 6i64),
                after := I64.add at 8i64 } in
        t
    else if scaled_xy
    then
        let sx : I64 := Bytes.i16 b at in
        let sy : I64 := Bytes.i16 b (I64.add at 2i64) in
        let t : Transform := { a := sx, bb := 0i64, c := 0i64, d := sy, after := I64.add at 4i64 } in
        t
    else if scaled
    then
        let s : I64 := Bytes.i16 b at in
        let t : Transform := { a := s, bb := 0i64, c := 0i64, d := s, after := I64.add at 2i64 } in
        t
    else
        let t : Transform := { a := 16384i64, bb := 0i64, c := 0i64, d := 16384i64, after := at } in
        t

/// A component's first argument: a signed word when `ARG_1_AND_2_ARE_WORDS` is
/// set, a signed BYTE otherwise. The narrow form is `int8`, not `uint8` -- a
/// component placed at x = -20 stores `0xEC`, and reading that unsigned would put
/// it at +236.
def arg_first (b : Bytes) (at : I64) (wide : Bool) : I64 :=
    if wide then Bytes.i16 b at else Bytes.i8 b at

/// A component's second argument: two bytes past the first in the word form, one
/// byte past it in the narrow form.
def arg_second (b : Bytes) (at : I64) (wide : Bool) : I64 :=
    if wide
    then Bytes.i16 b (I64.add at 2i64)
    else Bytes.i8 b (I64.add at 1i64)

/// Every component's outline, transformed and offset, appended in reverse order
/// (the accumulator is `List.cons`ed) and reversed once at the end.
#[terminating]
def place_components (b : Bytes) (m : Metrics) (comps : List GlyphComponent) (depth : I64)
    (acc : List (List OutlinePoint)) : List (List OutlinePoint) :=
    match comps {
        List.empty => List.reverse acc,
        List.cons comp rest =>
            let sub : Outline := glyph_outline_at b m comp.gid depth in
            let moved : List (List OutlinePoint) := move_contours comp sub.contours in
            place_components b m rest depth (List.append (List.reverse moved) acc),
    }

/// `cs` with `comp`'s transform and offset applied to every point. The transform
/// is `F2Dot14`, so each product is divided by 16384 and FLOORED -- rounding away
/// from zero would make a symmetric glyph asymmetric under a negative offset.
#[terminating]
def move_contours (comp : GlyphComponent) (cs : List (List OutlinePoint)) : List (List OutlinePoint) :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.cons (List.map (move_point comp) c) (move_contours comp rest),
    }

/// One point through `comp`'s transform: `(a*x + c*y)/16384 + dx`, and the same
/// for y with `b`. The names follow the font spec's own 2x2, where `b` is the
/// x-contribution of y.
def move_point (comp : GlyphComponent) (p : OutlinePoint) : OutlinePoint :=
    let x : I64 :=
        I64.add (I64.div (I64.add (I64.mul comp.a p.x) (I64.mul comp.c p.y)) 16384i64) comp.dx in
    let y : I64 :=
        I64.add (I64.div (I64.add (I64.mul comp.bb p.x) (I64.mul comp.d p.y)) 16384i64) comp.dy in
    { p with x := x, y := y }
