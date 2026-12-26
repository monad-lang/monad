/// The computed-value layer: a node's cascaded declarations, resolved to the
/// numbers a layout solver asks for.
///
/// `plans/products/understory-architecture.md` S6's v1 CSS column, and the seam M3
/// needs. The style stage (`style.mo`) produces `List CssDecl` -- PROPERTY/COMPONENT
/// pairs that keep their source spelling, because `motes/css`'s printer contract is
/// that a value re-renders as it was written. A layout solver cannot add `"10px"` to a
/// width, so exactly one place turns text into geometry, and this is it.
///
/// ## Why this is a separate module rather than part of `style.mo`
///
/// The style stage's output is a faithful record of WHAT THE CASCADE DECIDED; a
/// computed style is an interpretation of that record for ONE consumer. Keeping them
/// apart is what lets a second consumer (paint, M5) read the same declarations through
/// its own vocabulary without either one owning the other, and it keeps `style.mo`'s
/// differential oracle (`style_reference`) meaningful -- it produces declarations, not
/// numbers, so it cannot be diffed against a solver.
///
/// ## The v1 length decision, stated rather than implied
///
/// A length resolves from `px`, a unitless `0`, and `em`:
///
///   * `px`   -- absolute, the common case in the oak_ui corpus;
///   * unitless -- a bare number is treated as px. CSS accepts a unitless number only
///     for `0`, and the corpus's only bare numbers ARE `0` (`padding: 0`), so the
///     permissive reading cannot change a real sheet's meaning;
///   * `em`   -- relative to the element's OWN computed `font-size`, which is resolved
///     top-down by `font_size_at` below.
///
/// ## Units: `px`, `em`, `rem` and `%`
///
/// `px` is exact, `em` is relative to the element's own font size (resolved here, because
/// `font-size` is known here), and `rem` is relative to the ROOT font size -- which in v1 is
/// always `default_font_size`, since no declaration can change the root's size (`html`'s
/// `font-size` would, and a `rem` inside the same block that sets it would then depend on
/// declaration order; resolving `rem` against the initial value is what every browser does for
/// the root itself, and it is the only value this layer can know).
///
/// `%` is the one that CANNOT be resolved here. A percentage is relative to the containing
/// block, which only the solver knows, so `CssLength` carries it as a THIRD constructor
/// (`length_pct`) and `layout.mo` resolves it against the width the parent hands down. That is the
/// same split `auto` already has: the cascade says WHAT, the solver says HOW MUCH.
///
/// Every other unit (`vh`, `vw`, `fr`, `pt`, `ch`, ...) resolves to `auto`, the honest answer for
/// a v1 that does not implement them: `auto` is CSS's own "the solver decides", so an
/// unimplemented unit degrades to intrinsic sizing rather than to a wrong absolute number.
use std::derive {derive_beq}
use std::parse {Parse.f64}
use init::string {}
use init::shared {Shared, Shared.read_with}
use canopy_layout {Edges}
use css::lib {CssDecl, Component, CssDecl.prop, CssDecl.value}

/// A resolved CSS length, for the properties M3 lays out.
///
/// Two constructors, not a `F64` with a sentinel: `auto` is a different QUESTION, not a
/// zero, and the solver's answer to it (intrinsic, or fill-available) is the whole
/// difference between a block box and an inline one.
#[derive BEq]
pub type CssLength {
    /// The solver decides: fill the available space (block) or shrink to content.
    length_auto,
    /// Exactly this many CSS pixels.
    length_px (px : F64),
    /// This FRACTION of the containing block's relevant extent -- 0.5 is `50%`.
    ///
    /// A fraction rather than a percentage so the solver multiplies once and no `100.0` appears
    /// at a call site. It stays unresolved through the cascade because only the solver knows the
    /// containing block; `layout.mo`'s `resolve_length` is where it becomes pixels.
    length_pct (fraction : F64),
}

// `Copy`, because a length is a tag plus a float and a solver reads one three times while
// boxing a node (declared? `auto`? then its value). Written by hand -- `#[derive Copy]` is
// `std::derive`'s macro and this mote reaches only `init` and `std`'s `derive_beq`, the same
// reason `types.mo`'s header gives for every instance there.
pub instance Copy CssLength {
    def copy (l : CssLength) : Pair CssLength CssLength := Pair.pair l l
}

/// The `display` property, reduced to what M3 lays out.
///
/// `list-item` and the table/inline-block values are absent deliberately: v1's CSS
/// column (S6) is `block | inline | none`, and a value this mote cannot lay out must
/// land on one of these three rather than be invented as a fourth. `CssDisplay.of_name`
/// maps everything else to `display_block`, which is CSS's own initial value.
#[derive BEq]
pub type CssDisplay {
    display_block,
    display_inline,
    display_none,
}

/// The `overflow` property, reduced to what paint needs: whether a box clips.
///
/// CSS has `visible | hidden | scroll | auto | clip`; v1 keeps the two that change what a
/// display list can DRAW. `scroll` and `auto` mean "clip and maybe show scrollbars", and a v1
/// with no scrollbars and no scrolling is exactly `hidden` -- so mapping them there is honest
/// rather than lossy, while inventing a constructor nothing reads would be lossy in the other
/// direction (a value that looks implemented).
#[derive BEq]
pub type CssOverflow {
    /// Content may paint outside the box. CSS's initial value.
    overflow_visible,
    /// Content is clipped to the box.
    overflow_hidden,
}

// `Copy`, because paint asks one box's overflow twice while emitting it (whether to push a
// clip, and again when deciding whether the pop follows), which is the `Rect` argument again.
pub instance Copy CssOverflow {
    def copy (o : CssOverflow) : Pair CssOverflow CssOverflow := Pair.pair o o
}

/// Whether this overflow clips its content.
pub def CssOverflow.clips (o : CssOverflow) : Bool :=
    match o {
        CssOverflow.overflow_visible => Bool.false,
        CssOverflow.overflow_hidden => Bool.true,
    }

/// A keyword to the value paint reads.
///
/// Anything unrecognised is `visible`, CSS's initial value: a typo must not silently start
/// clipping a page. `scroll` and `auto` map to `hidden` for the reason the type records.
pub def CssOverflow.of_name (name : String) : CssOverflow :=
    if String.beq name "hidden" then CssOverflow.overflow_hidden
    else if String.beq name "scroll" then CssOverflow.overflow_hidden
    else if String.beq name "auto" then CssOverflow.overflow_hidden
    else CssOverflow.overflow_visible

/// One element's resolved style: the properties the layout solver reads.
///
/// A plain record of geometry, `Edges` from `canopy_layout` rather than a second
/// four-`F64` type -- the same reasoning `types.mo` gives for sharing `Rect`: a private
/// `Edges` would make every conversion between the engine's two notions of padding
/// explicit for no gain.
///
/// Not `#[derive Copy]`: it holds four `Edges`, each of which IS `Copy`, so the derived
/// instance would dispatch fine -- but a computed style is produced once per node and
/// read once by that node's own arrangement, which is the affine rule's ordinary case.
/// The one place it must be re-read (a measure pass and an arrange pass over the same
/// node) reads it through `Shared` instead, exactly as `style.mo` does.
pub struct ComputedStyle {
    display : CssDisplay,
    width : CssLength,
    height : CssLength,
    margin : Edges,
    padding : Edges,
    border : Edges,
    font_size : F64,
    /// The line box height, or `auto` for the measurer's own (`line-height`).
    ///
    /// A `CssLength` rather than an `F64`, because `line-height: normal` and `line-height: 1.65`
    /// are different questions: `normal` means "whatever the font's own metrics say" (the
    /// measurer answers it), while a number or a length is a FIXED height the author chose.
    /// Collapsing `auto` to a number here would bake one measurer's answer into the cascade.
    ///
    /// `line-height: 1.65` -- a bare number -- is CSS's unitless form and means 1.65 times the
    /// element's own font size. `unit_length` treats a bare number as px for the BOX properties,
    /// which is right there (`padding: 0`) and wrong here, so `line_height_of_decls` resolves the
    /// unitless form itself before this field ever sees it (see `line_height_css`).
    line_height : CssLength,
    overflow : CssOverflow,
    /// The background colour, packed RGB (`0xRRGGBB`), or `color_none`.
    background : I64,
    /// The text colour, packed RGB (`0xRRGGBB`), or `color_none`.
    color : I64,
}

// The layout solver reads several fields of one node's style while arranging it
// (`cs.padding` for the content origin, `cs.width` for the box, `cs.margin` for the
// flow advance), which is ordinary code rather than a semantic duplicate -- the same
// test `types.mo`'s header applies to `Rect` and `Viewport`.
pub instance Copy ComputedStyle {
    def copy (c : ComputedStyle) : Pair ComputedStyle ComputedStyle := Pair.pair c c
}

/// No colour: CSS's `transparent`/`currentColor` absence, and what a box with no declared
/// background or colour resolves to.
///
/// A sentinel rather than an `Option I64` because a `ComputedStyle` is `Copy` and an
/// `Option I64` inside one would need a hand-written `Copy (Option A)` the mote declines to
/// add (`copy.mo`'s "no `Copy` for a heap inductive", applied to a sum). `-1` cannot collide
/// with a packed colour: a packed RGB is `0 .. 0xFFFFFF`, and every byte of it is
/// non-negative.
pub def color_none : I64 := I64.neg 1i64

/// Whether `color` names an actual colour.
pub def color_is_set (color : I64) : Bool := Bool.not (I64.beq color color_none)

/// Pack 8-bit channels into a colour. Alpha is dropped: v1's rasteriser is opaque.
///
/// The packing is `0xRRGGBB`, which is what `cmd_fill` carries and what
/// `canopy_paint::Color.rgb` multiplies into float channels, so a display list can be handed
/// to Canopy without an intermediate type.
pub def color_of_rgb (r : I64) (g : I64) (b : I64) : I64 :=
    I64.add (I64.mul (channel r) 65536i64)
        (I64.add (I64.mul (channel g) 256i64) (channel b))

/// `v` clamped to a channel and shifted into place: `0..255`.
def channel (v : I64) : I64 :=
    if I64.lt v 0i64 then 0i64 else if I64.gt v 255i64 then 255i64 else v

/// The red channel of a packed colour.
pub def color_red (color : I64) : I64 := I64.div (channel color) 65536i64

/// The green channel of a packed colour.
pub def color_green (color : I64) : I64 :=
    I64.div (I64.sub (channel color) (I64.mul (color_red color) 65536i64)) 256i64

/// The blue channel of a packed colour.
pub def color_blue (color : I64) : I64 :=
    I64.sub (channel color) (I64.add (I64.mul (color_red color) 65536i64) (I64.mul (color_green color) 256i64))

/// The CSS named colours a v1 sheet actually uses, plus the two spellings that mean "no colour".
///
/// A short list rather than the full 148: every entry is one someone must keep right, and a
/// name this table does not know resolves to `color_none` -- which paints nothing rather than
/// a wrong colour. That is the same "degrade to nothing, never to a wrong value" rule the
/// length resolver follows for unimplemented units.
///
/// `transparent` and `currentColor` are `color_none` for the same reason they are absent from
/// CSS's own `color` resolution in v1: a v1 rasteriser is opaque and has no cascade for
/// `currentColor` to read.
pub def color_of_name (name : String) : I64 :=
    if String.beq name "black" then color_of_rgb 0i64 0i64 0i64
    else if String.beq name "white" then color_of_rgb 255i64 255i64 255i64
    else if String.beq name "red" then color_of_rgb 255i64 0i64 0i64
    else if String.beq name "green" then color_of_rgb 0i64 128i64 0i64
    else if String.beq name "blue" then color_of_rgb 0i64 0i64 255i64
    else if String.beq name "gray" then color_of_rgb 128i64 128i64 128i64
    else if String.beq name "grey" then color_of_rgb 128i64 128i64 128i64
    else if String.beq name "silver" then color_of_rgb 192i64 192i64 192i64
    else if String.beq name "yellow" then color_of_rgb 255i64 255i64 0i64
    else if String.beq name "orange" then color_of_rgb 255i64 165i64 0i64
    else if String.beq name "purple" then color_of_rgb 128i64 0i64 128i64
    else if String.beq name "navy" then color_of_rgb 0i64 0i64 128i64
    else if String.beq name "teal" then color_of_rgb 0i64 128i64 128i64
    else color_none

/// The default font size, in px: CSS's `medium` at a 16 px root.
pub def default_font_size : F64 := 16.0

/// CSS's initial values, as one value.
pub def ComputedStyle.initial : ComputedStyle :=
    { display := CssDisplay.display_block,
        width := CssLength.length_auto,
        height := CssLength.length_auto,
        margin := Edges.zero,
        padding := Edges.zero,
        border := Edges.zero,
        font_size := default_font_size,
        line_height := CssLength.length_auto,
        overflow := CssOverflow.overflow_visible,
        background := color_none,
        color := color_none }

// ═══ Names to values ═══

/// A `display` keyword to the value M3 lays out.
///
/// Anything unrecognised is `display_block`, CSS's initial value. That direction is
/// chosen rather than `display_inline` because a block is what an unstyled element is,
/// so a typo degrades to the default rather than to inline flow.
pub def CssDisplay.of_name (name : String) : CssDisplay :=
    if String.beq name "none" then CssDisplay.display_none
    else if String.beq name "inline" then CssDisplay.display_inline
    else CssDisplay.display_block

/// Whether a box with this display generates no box at all.
pub def CssDisplay.is_none (d : CssDisplay) : Bool :=
    match d {
        CssDisplay.display_none => Bool.true,
        CssDisplay.display_block => Bool.false,
        CssDisplay.display_inline => Bool.false,
    }

// ═══ Length resolution ═══

/// The LONGEST prefix of `text` that is a number, and the unit that follows it.
///
/// Longest-first, not shortest-first, because `1e5px` has to split as `1e5` + `px`
/// rather than `1` + `e5px`: an exponent's `e` is a letter, so a shortest-prefix scan
/// would take the unit to begin at it. The strings here are at most a handful of bytes,
/// so the quadratic scan costs nothing and buys the whole rule.
///
/// `Pair "" ""` when not even the first byte is numeric -- a caller turns that into
/// `length_auto`.
def split_dimension (text : String) : Pair String String :=
    split_at_longest_number text (String.length text)

/// Split `text` at `at`, descending while the head is not a number.
#[partial]
def split_at_longest_number (text : String) (at : I64) : Pair String String :=
    if I64.lt at 1i64 then
        // Nothing numeric at all: the whole text is the "unit" of an unparseable value.
        Pair.pair "" text
    else
        let head : String := String.slice text 0 at in
        match Parse.f64 head {
            Option.some _ => Pair.pair head (String.slice text at (I64.sub (String.length text) at)),
            Option.none => split_at_longest_number text (I64.sub at 1i64),
        }

/// A component's numeric part, if it is a number at all.
pub def numeric_part (c : Component) : Option String :=
    match c {
        Component.comp_number text =>
            match split_dimension text {
                // The split is destructured and handed on rather than tested in place:
                // a `match` binder is typed by the payload VARIABLE (`A`), not by the
                // constructor, so reading `num` twice in the arm is an affine error even
                // though a `String` is `Copy`. `M0-NOTES.md` §7 records the same trap.
                Pair.pair num _ => checked_number num,
            },
        Component.comp_ident _ => Option.none,
        Component.comp_string _ => Option.none,
        Component.comp_hash _ => Option.none,
        Component.comp_function _ _ => Option.none,
        Component.comp_comma => Option.none,
    }

/// `num` as an `Option`, empty meaning "no number here".
def checked_number (num : String) : Option String :=
    if String.is_empty num then Option.none else Option.some num

/// A component's unit (`"px"`, `"em"`, `"%"`), or `""` for a bare number.
pub def unit_part (c : Component) : String :=
    match c {
        Component.comp_number text =>
            match split_dimension text {
                Pair.pair num unit => unit,
            },
        Component.comp_ident _ => "",
        Component.comp_string _ => "",
        Component.comp_hash _ => "",
        Component.comp_function _ _ => "",
        Component.comp_comma => "",
    }

/// A component as a length, relative to `font_size`.
///
/// See the module header for which units resolve and why the rest become `auto`.
pub def CssLength.of_component (c : Component) (font_size : F64) : CssLength :=
    match numeric_part c {
        Option.none => CssLength.length_auto,
        Option.some text =>
            match Parse.f64 text {
                Option.none => CssLength.length_auto,
                Option.some value => unit_length (unit_part c) value font_size,
            },
    }

/// `value` in `unit`, at `font_size`.
///
/// Multiplication goes through the `*` operator rather than `F64.mul`: `F64.mul` is
/// declared without `pub` in `init::number` (only `sub`/`beq`/`gt` are exported), while
/// `*` dispatches through the `HMul` bridge to the `Mul F64` instance, which IS
/// exported. `std/src/parse.mo`'s header records the same asymmetry for `+`/`-`/`/`.
def unit_length (unit : String) (value : F64) (font_size : F64) : CssLength :=
    if String.is_empty unit then CssLength.length_px value
    else if String.beq unit "px" then CssLength.length_px value
    else if String.beq unit "em" then CssLength.length_px (value * font_size)
    // `rem`: relative to the ROOT font size, which in v1 is always the initial value (see the
    // module note above: nothing this layer can see changes it).
    else if String.beq unit "rem" then CssLength.length_px (value * default_font_size)
    else if String.beq unit "%" then CssLength.length_pct (value / 100.0)
    else CssLength.length_auto

/// A length as its pixel value, or `fallback` for `auto`.
pub def CssLength.px_or (l : CssLength) (fallback : F64) : F64 :=
    match l {
        CssLength.length_px px => px,
        // A percentage is NOT this function's to answer: a caller that reaches it has no containing
        // block, so `fallback` is the only honest answer, exactly as for `auto`. `resolve_length` in
        // `layout.mo` is the one that knows a percentage has a value.
        CssLength.length_pct _ => fallback,
        CssLength.length_auto => fallback,
    }

/// Whether the length is the solver's to decide.
pub def CssLength.is_auto (l : CssLength) : Bool :=
    match l {
        CssLength.length_px _ => Bool.false,
        CssLength.length_pct _ => Bool.false,
        CssLength.length_auto => Bool.true,
    }

// ═══ Box shorthands ═══

/// Up to four leading value components, in source order.
///
/// A record rather than a `List`, because the shorthand's rule is positional ("the
/// third value is the bottom edge") and a fixed record makes that positional reading
/// total. It is also what keeps this file clear of a language limitation: `List.cons a
/// List.empty => …` -- a bare nullary constructor as a pattern's FINAL positional
/// argument -- is a parse error ("expected '('") in this checker, so a match that
/// counts list elements by nesting empty-list patterns cannot be written at all.
/// `motes/canopy_widgets/src/tests/widgets_tests.mo` and `motes/ply/src/rope.mo`
/// record the same limitation and route around it the same way; nothing here needs a
/// nested list pattern because the four-arm walk below fills slots instead.
struct FourVals {
    a : Option Component,
    b : Option Component,
    c : Option Component,
    d : Option Component,
}

/// `Copy` by a hand-written instance, the way `styled_node`'s `ArenaSlot` is and for the
/// same reason: every field is immutable data (a `Component` carries a `String` or an
/// `F64`), and the four sides of one shorthand read the same slot more than once
/// (`two_sides` reads `a` and `b` once each, but `four_sides` reaches every slot, and a
/// caller that asks "which sides were given" reads them again). `Copy (Option Component)`
/// has no instance and `init`'s `copy.mo` declines to add one for a heap inductive, so
/// the record is where the permission belongs -- exactly the argument `types.mo`'s
/// header makes for `Rect`, applied one level up.
pub instance Copy FourVals {
    def copy (f : FourVals) : Pair FourVals FourVals := Pair.pair f f
}

/// The `margin`/`padding`/`border-width` shorthand over 1-4 length values.
///
/// CSS's own rule, and the only one that covers the corpus: one value is all four
/// sides, two are vertical/horizontal, three are top/horizontal/bottom, four are
/// top/right/bottom/left. An EMPTY list is zero, which is what `margin: ;` means to
/// every browser in practice (an invalid declaration is dropped, and the initial value
/// is `0`).
pub def edges_of (values : List Component) (font_size : F64) : Edges :=
    edges_of_four (take_four values) font_size

/// The first four components of `vs`, in slots. Slots past the end are `none`.
///
/// Four single-arm walks rather than one nested match, per `FourVals`'s note: each
/// level matches only `List.empty` and `List.cons head tail`, which is the shape this
/// checker parses.
def take_four (vs : List Component) : FourVals :=
    match vs {
        List.empty => empty_four,
        List.cons a rest => take_four_b a rest,
    }

/// `a` plus the next three.
#[terminating]
def take_four_b (a : Component) (vs : List Component) : FourVals :=
    match vs {
        List.empty => { a := Option.some a, b := Option.none, c := Option.none, d := Option.none },
        List.cons b rest => take_four_c a b rest,
    }

/// `a`, `b` plus the next two.
#[terminating]
def take_four_c (a : Component) (b : Component) (vs : List Component) : FourVals :=
    match vs {
        List.empty =>
            { a := Option.some a, b := Option.some b, c := Option.none, d := Option.none },
        List.cons c rest => take_four_d a b c rest,
    }

/// `a`, `b`, `c` plus the next one. A fifth value and beyond is ignored: no box
/// shorthand takes more than four.
#[terminating]
def take_four_d (a : Component) (b : Component) (c : Component) (vs : List Component) : FourVals :=
    match vs {
        List.empty =>
            { a := Option.some a, b := Option.some b, c := Option.some c, d := Option.none },
        List.cons d _ =>
            { a := Option.some a, b := Option.some b, c := Option.some c, d := Option.some d },
    }

/// No values at all.
def empty_four : FourVals :=
    { a := Option.none, b := Option.none, c := Option.none, d := Option.none }

/// A shorthand's four slots interpreted by how many were given.
def edges_of_four (f : FourVals) (font_size : F64) : Edges :=
    if present f.d then four_sides f font_size
    else if present f.c then three_sides f font_size
    else if present f.b then two_sides f font_size
    else if present f.a then one_side f font_size
    else Edges.zero

/// Whether a slot was filled.
def present (o : Option Component) : Bool :=
    match o {
        Option.some _ => Bool.true,
        Option.none => Bool.false,
    }

/// A slot's length in px, or `fallback` when the slot is empty or not a length.
///
/// `auto` collapses to `fallback`, not to a sentinel: an `auto` MARGIN is real CSS
/// (auto-margin centring) that v1 does not implement, and collapsing it to `0` is what
/// makes a block stack the simple thing P5 and P7 are stated over.
def slot_px (o : Option Component) (font_size : F64) (fallback : F64) : F64 :=
    match o {
        Option.none => fallback,
        Option.some c => CssLength.px_or (CssLength.of_component c font_size) fallback,
    }

/// One value on every side.
def one_side (f : FourVals) (font_size : F64) : Edges :=
    let v : F64 := slot_px f.a font_size 0.0 in
    { top := v, right := v, bottom := v, left := v }

/// Vertical `a`, horizontal `b`.
def two_sides (f : FourVals) (font_size : F64) : Edges :=
    let v : F64 := slot_px f.a font_size 0.0 in
    let h : F64 := slot_px f.b font_size 0.0 in
    { top := v, right := h, bottom := v, left := h }

/// Top `a`, horizontal `b`, bottom `c`.
def three_sides (f : FourVals) (font_size : F64) : Edges :=
    let h : F64 := slot_px f.b font_size 0.0 in
    { top := slot_px f.a font_size 0.0, right := h, bottom := slot_px f.c font_size 0.0, left := h }

/// Top/right/bottom/left, in order.
def four_sides (f : FourVals) (font_size : F64) : Edges :=
    { top := slot_px f.a font_size 0.0,
        right := slot_px f.b font_size 0.0,
        bottom := slot_px f.c font_size 0.0,
        left := slot_px f.d font_size 0.0 }

// ═══ Resolving a declaration list ═══

/// `decls` interpreted at `font_size`.
///
/// The fold is `last declaration wins`, which is CORRECT here even though it would be
/// wrong in `style.mo`: the cascade has already run, so a property that appears more
/// than once in this list already lost its earlier values. (`style_cascade`'s
/// `winners_of` produces exactly one declaration per property; `style_reference`'s
/// `dedupe_last` does the same.) Re-deduplicating would be harmless and this is total
/// either way, so the fold simply overwrites.
pub def ComputedStyle.of_decls (decls : List CssDecl) : ComputedStyle :=
    // `font-size` first: every `em` in the same declaration block resolves against the
    // element's OWN font size, so it has to be known before the other properties are
    // read.
    //
    // The list is read TWICE (once to find the size, once to apply), so it goes behind a
    // `Shared` handle rather than being read twice directly -- the same restructure
    // `style.mo`'s `style_cascade` documents. A handle is `Copy` unconditionally, and
    // `Shared.read_with` hands the payload to the lambda, which may read it as often as the
    // two passes need.
    let source : Shared (List CssDecl) := Shared.of decls in
    Shared.read_with (fn ds =>
        let size : F64 := font_size_of ds default_font_size in
        apply_decls ds size (ComputedStyle.with_font_size size)) source

/// `decls` interpreted against `inherited_font_size`, which is what a non-root node does.
///
/// The two-argument form exists because `font-size` INHERITS: an `em` in a child's
/// declaration block resolves against the size the child inherits (so `font-size: 1.5em`
/// doubles a 16 px parent to 24 px), and only the walk knows what that is. `of_decls`
/// is the root case, where the inherited size is the document default.
/// The seed for `apply_decls`: the initial style, with `font_size` already resolved.
///
/// Seeding from `initial` alone is WRONG and was a live bug until M5 needed the number: a
/// declaration block with NO `font-size` of its own (every text run, and every element that
/// inherits) resolved to `ComputedStyle.initial`'s `default_font_size` rather than to the size
/// it inherited, so `div { font-size: 32px }` styled the div at 32 and its text at 16. The
/// resolved size has to be in the accumulator before the fold starts, because the `font-size`
/// arm only ever writes the value it was handed.
pub def ComputedStyle.with_font_size (size : F64) : ComputedStyle :=
    { display := CssDisplay.display_block,
        width := CssLength.length_auto,
        height := CssLength.length_auto,
        margin := Edges.zero,
        padding := Edges.zero,
        border := Edges.zero,
        font_size := size,
        line_height := CssLength.length_auto,
        overflow := CssOverflow.overflow_visible,
        background := color_none,
        color := color_none }

pub def ComputedStyle.of_decls_inheriting (decls : List CssDecl) (inherited_font_size : F64)
    : ComputedStyle :=
    let source : Shared (List CssDecl) := Shared.of decls in
    Shared.read_with (fn ds =>
        let size : F64 := font_size_of ds inherited_font_size in
        apply_decls ds size (ComputedStyle.with_font_size size)) source

/// The element's own `font-size`, resolved against `inherited`.
///
/// Inheritance lives in the walk (`layout.mo`'s `font_size_at`) rather than here: this
/// def answers "what does this declaration block say", and the walk answers "what does
/// it inherit".
#[terminating]
def font_size_of (decls : List CssDecl) (inherited : F64) : F64 :=
    declared_font_size decls inherited

/// The last `font-size` in `decls`, resolved against `inherited`.
#[terminating]
def declared_font_size (decls : List CssDecl) (inherited : F64) : F64 :=
    match decls {
        List.empty => inherited,
        List.cons d rest =>
            if String.beq (CssDecl.prop d) "font-size"
            then
                // `em` on `font-size` is relative to the PARENT's size, which is
                // exactly the `inherited` this fold carries.
                match CssLength.of_component (first_value (CssDecl.value d)) inherited {
                    CssLength.length_px px => declared_font_size rest px,
                    // A percentage `font-size` is relative to the PARENT's size, which is the
                    // `inherited` this fold carries -- the same basis `em` uses.
                    CssLength.length_pct fraction => declared_font_size rest (fraction * inherited),
                    CssLength.length_auto => declared_font_size rest inherited,
                }
            else declared_font_size rest inherited,
    }

/// `decls` folded onto `acc` at `font_size`.
#[terminating]
def apply_decls (decls : List CssDecl) (font_size : F64) (acc : ComputedStyle) : ComputedStyle :=
    match decls {
        List.empty => acc,
        List.cons d rest =>
            let next : ComputedStyle := apply_decl d font_size acc in
            apply_decls rest font_size next,
    }

/// One declaration applied. Unrecognised properties are ignored, which is CSS's own
/// behaviour and the reason a sheet may carry `:hover` rules the renderer never uses.
///
/// ## Shorthands and longhands, and what order means here
///
/// CSS resolves `margin: 1em 0; margin-top: 6px` by SOURCE ORDER: the longhand wins because it
/// came second. This fold is "last wins" over a list the cascade already ranked, so it answers
/// the same thing as long as the list is in RANK order ascending -- which `style.mo`'s `winners`
/// establishes (and documents: a property keeps its first-appearance POSITION, so distinct
/// properties are not ordered by their winning declaration, but for a shorthand and its
/// longhands within one rule every declaration shares all four ranking keys and only source
/// order separates them, which rank order reproduces).
///
/// So a longhand writes ONE edge and leaves the other three where they are. `edges_with` is that
/// operation, and it is the reason the longhand arms below can share one shape.
///
/// A struct UPDATE (`{ acc with margin := … }`) rather than a fourteen-field literal: the literal
/// was written out for every property, and adding `border-top-width` to it by hand is how a
/// field gets dropped. The update reads as the one thing the arm changes.
pub def apply_decl (d : CssDecl) (font_size : F64) (acc : ComputedStyle) : ComputedStyle :=
    let prop : String := CssDecl.prop d in
    let values : List Component := CssDecl.value d in
    if String.beq prop "display" then { acc with display := CssDisplay.of_name (ident_of (first_value values)) }
    else if String.beq prop "width" then { acc with width := CssLength.of_component (first_value values) font_size }
    else if String.beq prop "height" then { acc with height := CssLength.of_component (first_value values) font_size }
    else if String.beq prop "margin" then { acc with margin := edges_of values font_size }
    else if String.beq prop "padding" then { acc with padding := edges_of values font_size }
    // `border-width` and `border` both give the four widths v1 needs. `border: 1px solid red` is a
    // shorthand whose FIRST length is the width and whose remaining terms are style/colour, so the
    // width reader takes the leading values and stops at the first non-length -- which is exactly
    // `edges_of` fed the leading run.
    else if String.beq prop "border-width" then { acc with border := edges_of values font_size }
    else if String.beq prop "border" then { acc with border := edges_of (leading_lengths values) font_size }
    else if String.beq prop "overflow" then
        { acc with overflow := CssOverflow.of_name (ident_of (first_value values)) }
    else if String.beq prop "background" then { acc with background := color_of_first_value values }
    else if String.beq prop "background-color" then { acc with background := color_of_first_value values }
    else if String.beq prop "color" then { acc with color := color_of_first_value values }
    else if String.beq prop "border-color" then border_color_decl values acc
    else if String.beq prop "font-size" then
        // Already folded in by `font_size_of`; keeping the field in step matters for a caller that
        // inspects the style rather than laying it out.
        { acc with font_size := font_size }
    else if String.beq prop "line-height" then
        { acc with line_height := line_height_css (first_value values) font_size }
    // `max-width`: a declared WIDTH acts as a CAP rather than a replacement. `CssLength` carries a
    // cap as its own `px` value, so a cap that is tighter than the width replaces it and a looser
    // one leaves it -- which is the whole of `max-width`'s meaning for a solver that has no
    // shrink-to-fit.
    else if String.beq prop "max-width" then max_width_decl (first_value values) font_size acc
    // A LONGHAND: one edge of one box property. `auto` for a margin is real CSS (auto-margin
    // centring) that v1 does not implement, and `slot_px` collapses it to the edge's existing
    // value rather than to zero -- so `margin: 0 8px; margin-left: auto` keeps 8 and does not
    // silently re-centre a block the page never asked to centre.
    else if String.beq prop "margin-top" then { acc with margin := edges_with acc.margin TOP (slot_px_value values font_size acc.margin.top) }
    else if String.beq prop "margin-right" then { acc with margin := edges_with acc.margin RIGHT (slot_px_value values font_size acc.margin.right) }
    else if String.beq prop "margin-bottom" then { acc with margin := edges_with acc.margin BOTTOM (slot_px_value values font_size acc.margin.bottom) }
    else if String.beq prop "margin-left" then { acc with margin := edges_with acc.margin LEFT (slot_px_value values font_size acc.margin.left) }
    else if String.beq prop "padding-top" then { acc with padding := edges_with acc.padding TOP (slot_px_value values font_size acc.padding.top) }
    else if String.beq prop "padding-right" then { acc with padding := edges_with acc.padding RIGHT (slot_px_value values font_size acc.padding.right) }
    else if String.beq prop "padding-bottom" then { acc with padding := edges_with acc.padding BOTTOM (slot_px_value values font_size acc.padding.bottom) }
    else if String.beq prop "padding-left" then { acc with padding := edges_with acc.padding LEFT (slot_px_value values font_size acc.padding.left) }
    else if String.beq prop "border-top-width" then { acc with border := edges_with acc.border TOP (slot_px_value values font_size acc.border.top) }
    else if String.beq prop "border-right-width" then { acc with border := edges_with acc.border RIGHT (slot_px_value values font_size acc.border.right) }
    else if String.beq prop "border-bottom-width" then { acc with border := edges_with acc.border BOTTOM (slot_px_value values font_size acc.border.bottom) }
    else if String.beq prop "border-left-width" then { acc with border := edges_with acc.border LEFT (slot_px_value values font_size acc.border.left) }
    // `border-top: 2px solid` and the rest: the width is the LEADING LENGTH, exactly as `border`
    // reads it, and a side with no length (`border-top: solid red`) leaves the width alone --
    // `slot_px_value` answers the existing value for a value it cannot read, which is where this
    // differs from the box shorthands above (those default to 0 and are right to: a shorthand
    // STATES all four sides, a longhand states one).
    else if String.beq prop "border-top" then { acc with border := edges_with acc.border TOP (slot_px_value (leading_lengths values) font_size acc.border.top) }
    else if String.beq prop "border-right" then { acc with border := edges_with acc.border RIGHT (slot_px_value (leading_lengths values) font_size acc.border.right) }
    else if String.beq prop "border-bottom" then { acc with border := edges_with acc.border BOTTOM (slot_px_value (leading_lengths values) font_size acc.border.bottom) }
    else if String.beq prop "border-left" then { acc with border := edges_with acc.border LEFT (slot_px_value (leading_lengths values) font_size acc.border.left) }
    else acc

/// A `line-height` value as the computed field.
///
/// `normal` (and anything unreadable) is `length_auto`: the measurer decides. A bare NUMBER is
/// CSS's unitless form and multiplies the element's own font size -- `line-height: 1.65` at 16 px
/// is 26.4 px -- which is why this cannot go through `CssLength.of_component`, whose bare-number
/// rule is "px" (right for `padding: 0`, wrong here). A length with a unit (`1.65em`, `20px`)
/// resolves normally.
pub def line_height_css (c : Component) (font_size : F64) : CssLength :=
    let unit : String := unit_part c in
    match numeric_part c {
        Option.none => CssLength.length_auto,
        Option.some text =>
            match Parse.f64 text {
                Option.none => CssLength.length_auto,
                Option.some value =>
                    // Empty unit is the unitless multiplier form. `em` also means "times the font
                    // size", so the two share a branch -- `unit_length` answers the same for `em`.
                    // A PERCENTAGE is the same rule again (CSS: a percentage `line-height` is
                    // relative to the element's own font size), which is why it resolves here rather
                    // than being carried to the solver as a containing-block fraction.
                    if String.is_empty unit then CssLength.length_px (value * font_size)
                    else if String.beq unit "%" then CssLength.length_px ((value / 100.0) * font_size)
                    else unit_length unit value font_size,
            },
    }

/// The `max-width` arm of `apply_decl`: a cap that only ever lowers the width.
///
/// `auto` (CSS's initial value) and an unreadable value leave the width alone. A cap WIDER than
/// the current width also leaves it alone -- `max-width` is an upper bound, not a target -- and a
/// cap on an `auto` width becomes the width, which is the docgen layout in one line
/// (`max-width: 860px` on a block that would otherwise fill the viewport).
def max_width_decl (c : Component) (font_size : F64) (acc : ComputedStyle) : ComputedStyle :=
    match CssLength.of_component c font_size {
        // `max-width: auto` is the initial value, and a PERCENTAGE cap has no basis here (the
        // cascade has no containing block), so both leave the width alone. A percentage cap is a
        // known gap, recorded in the plan: it would need the solver, and `max-width` is already
        // folded into `width` before the solver sees it.
        CssLength.length_auto => acc,
        CssLength.length_pct _ => acc,
        CssLength.length_px cap => { acc with width := capped_width acc.width cap },
    }

/// `width` limited to `cap`.
def capped_width (width : CssLength) (cap : F64) : CssLength :=
    match width {
        CssLength.length_auto => CssLength.length_px cap,
        // A cap only ever LOWERS the width, so it applies when it is the smaller of the two.
        // `F64.lt` is private (`init/number.mo`), which is why the comparison goes through `<`.
        CssLength.length_px px => CssLength.length_px (if cap < px then cap else px),
        // A percentage width under a pixel cap: the cap wins, because it is the only one of the two
        // that is known here. `width: 100%; max-width: 860px` -- the docgen column -- is exactly this
        // shape, so it must resolve to 860 and not to the viewport.
        CssLength.length_pct _ => CssLength.length_px cap,
    }

/// The `border-color` arm of `apply_decl`.
///
/// The border is drawn in the element's own text colour, so a declared border colour is recorded
/// AS that colour rather than as a fifth colour field nobody reads (`paint.mo`'s rule).
/// `color_none` leaves the existing colour alone: an unreadable colour must not clear one that
/// was already declared.
def border_color_decl (values : List Component) (acc : ComputedStyle) : ComputedStyle :=
    let declared : I64 := color_of_first_value values in
    if color_is_set declared then { acc with color := declared } else acc

/// Which edge of an `Edges` a longhand names.
pub type Side {
    side_top,
    side_right,
    side_bottom,
    side_left,
}

/// `TOP`, as a value.
def TOP : Side := Side.side_top

/// `RIGHT`, as a value.
def RIGHT : Side := Side.side_right

/// `BOTTOM`, as a value.
def BOTTOM : Side := Side.side_bottom

/// `LEFT`, as a value.
def LEFT : Side := Side.side_left

/// `e` with `side` set to `v`, the other three edges untouched.
pub def edges_with (e : Edges) (side : Side) (v : F64) : Edges :=
    match side {
        Side.side_top => { top := v, right := e.right, bottom := e.bottom, left := e.left },
        Side.side_right => { top := e.top, right := v, bottom := e.bottom, left := e.left },
        Side.side_bottom => { top := e.top, right := e.right, bottom := v, left := e.left },
        Side.side_left => { top := e.top, right := e.right, bottom := e.bottom, left := v },
    }

/// A longhand's ONE value as a length in px, or `fallback` when it names no length.
///
/// `fallback` rather than zero, which is the opposite of `slot_px`'s choice and deliberately so:
/// a box SHORTHAND states all four sides (so an edge it cannot read is that edge's zero), while a
/// LONGHAND states one side and says nothing about the rest -- so an unreadable longhand (an
/// `auto` margin, most commonly) leaves the edge as the cascade already had it.
pub def slot_px_value (values : List Component) (font_size : F64) (fallback : F64) : F64 :=
    match values {
        List.empty => fallback,
        List.cons c _ => CssLength.px_or (CssLength.of_component c font_size) fallback,
    }

/// A colour from a declaration's first component: a hash (`#fa0`, `#ffaa00`) or a name.
///
/// The `#rgb` three-digit form is widened by doubling each digit (`#f80` -> `#ff8800`), which is
/// CSS's own rule and the one shorthand authors actually write. Anything unparseable is
/// `color_none`: a colour that cannot be read must not paint something else.
pub def color_of_component (c : Component) : I64 :=
    match c {
        Component.comp_hash digits => color_of_hex digits,
        Component.comp_ident name => color_of_name name,
        Component.comp_number _ => color_none,
        Component.comp_string _ => color_none,
        Component.comp_function _ _ => color_none,
        Component.comp_comma => color_none,
    }

/// `#rrggbb` or `#rgb`, as a packed colour.
///
/// A length that is neither three nor six, or a non-hex byte, is `color_none`.
///
/// BOTH paths check before packing, and that is not redundancy: `hex_digit_at` answers -1 for a
/// non-hex byte, and `color_of_rgb` would pack that -1 as a real channel -- `#gg0000` becomes
/// `color_of_rgb (-1) 0 0`, which is -65536. `color_none` is -1 and `color_is_set` tests only
/// against that, so -65536 reads as a REAL colour and paints a bogus fill. The 3-digit path
/// always checked (`color_digits_ok`); the 6-digit path did not, which is the bug this fixes.
pub def color_of_hex (digits : String) : I64 :=
    let width : I64 := String.length digits in
    if I64.beq width 6i64
    then
        let r : I64 := hex_pair digits 0i64 in
        let g : I64 := hex_pair digits 2i64 in
        let b : I64 := hex_pair digits 4i64 in
        if color_digits_ok r g b then color_of_rgb r g b else color_none
    else if I64.beq width 3i64
    then
        let r : I64 := hex_digit_at digits 0i64 in
        let g : I64 := hex_digit_at digits 1i64 in
        let b : I64 := hex_digit_at digits 2i64 in
        if color_digits_ok r g b
        then color_of_rgb (widen r) (widen g) (widen b)
        else color_none
    else color_none

/// A 0-15 digit widened to its 0-255 channel (`f` -> `ff`), or -1 when the digit is bad.
///
/// Takes the raw digit rather than being applied after `color_digits_ok`, so a bad digit still
/// propagates a negative channel for the caller's check instead of being masked to 0.
def widen (digit : I64) : I64 :=
    if I64.lt digit 0i64 then I64.neg 1i64 else I64.add (I64.mul digit 16i64) digit

/// Whether all three channels came from real hex digits (their `hex_digit_at` read succeeded).
def color_digits_ok (r : I64) (g : I64) (b : I64) : Bool :=
    Bool.and
        (Bool.and (Bool.not (I64.lt r 0i64)) (Bool.not (I64.lt g 0i64)))
        (Bool.not (I64.lt b 0i64))

/// The byte pair at `at` in `s`, as 0-255, or -1 when either byte is not hex.
def hex_pair (s : String) (at : I64) : I64 :=
    let high : I64 := hex_digit_at s at in
    let low : I64 := hex_digit_at s (I64.add at 1i64) in
    if Bool.and (I64.lt high 0i64) (I64.lt low 0i64)
    then I64.neg 1i64
    else if I64.lt high 0i64 then I64.neg 1i64
    else if I64.lt low 0i64 then I64.neg 1i64
    else I64.add (I64.mul high 16i64) low

/// The hex value (0-15) of the byte at `at`, or -1 when it is not a hex digit or past the end.
pub def hex_digit_at (s : String) (at : I64) : I64 :=
    match byte_of s at {
        Option.none => I64.neg 1i64,
        Option.some b => hex_value b,
    }

/// A byte's hex value (0-15), or -1 when it is not a hex digit.
///
/// The byte is taken as a plain `U8` PARAMETER rather than matched out of an `Option` in the
/// caller: a `match` binder is typed by the payload VARIABLE (`A`), not by the constructor, so
/// the five reads this needs in one arm are an affine error -- the same trap `numeric_part`'s
/// note records for `String`.
def hex_value (b : U8) : I64 :=
    if Bool.and (Bool.not (U8.lt b 48u8)) (Bool.not (U8.gt b 57u8))
    then U8.to_i64 (U8.sub b 48u8)
    else if Bool.and (Bool.not (U8.lt b 97u8)) (Bool.not (U8.gt b 102u8))
    then I64.add (U8.to_i64 (U8.sub b 97u8)) 10i64
    else if Bool.and (Bool.not (U8.lt b 65u8)) (Bool.not (U8.gt b 70u8))
    then I64.add (U8.to_i64 (U8.sub b 65u8)) 10i64
    else I64.neg 1i64

/// The byte at `at` of `s`, dropping the front rather than indexing.
///
/// A compiled `String.get s i` for `i != 0` pays a `strlen` (`init/src/string.mo:57`), and a
/// colour literal is at most six bytes, so the drop-walk is both exact and cheap.
#[partial]
def byte_of (s : String) (at : I64) : Option U8 :=
    if I64.lt at 0i64 then Option.none
    else if String.is_empty s then Option.none
    else if I64.beq at 0i64 then String.get s 0i64
    else byte_of (String.drop 1i64 s) (I64.sub at 1i64)

/// The colour named by a declaration's first component.
def color_of_first_value (values : List Component) : I64 :=
    color_of_component (first_value values)

/// The leading run of length-valued components: how `border: 1px solid red` is read.
#[terminating]
def leading_lengths (values : List Component) : List Component :=
    match values {
        List.empty => List.empty,
        List.cons c rest =>
            if is_lengthish c then List.cons c (leading_lengths rest) else List.empty,
    }

/// Whether a component starts with a number, and so might be a length.
def is_lengthish (c : Component) : Bool :=
    match numeric_part c {
        Option.some _ => Bool.true,
        Option.none => Bool.false,
    }

/// A component that names a keyword (`block`, `none`).
def ident_of (c : Component) : String :=
    match c {
        Component.comp_ident name => name,
        Component.comp_string _ => "",
        Component.comp_number _ => "",
        Component.comp_hash _ => "",
        Component.comp_function _ _ => "",
        Component.comp_comma => "",
    }

/// The first value component, or the comma (an empty value is not a length).
def first_value (values : List Component) : Component :=
    match values {
        List.empty => Component.comp_comma,
        List.cons c _ => c,
    }

// ═══ Accessors ═══

/// How the box participates in flow.
pub def ComputedStyle.display (c : ComputedStyle) : CssDisplay := c.display

/// The declared width.
pub def ComputedStyle.width (c : ComputedStyle) : CssLength := c.width

/// The declared height.
pub def ComputedStyle.height (c : ComputedStyle) : CssLength := c.height

/// The outer margin.
pub def ComputedStyle.margin (c : ComputedStyle) : Edges := c.margin

/// The padding between the border box and the content box.
pub def ComputedStyle.padding (c : ComputedStyle) : Edges := c.padding

/// The border widths.
pub def ComputedStyle.border (c : ComputedStyle) : Edges := c.border

/// The element's own font size in px.
pub def ComputedStyle.font_size (c : ComputedStyle) : F64 := c.font_size

/// The line box height, or `auto` for the measurer's own.
pub def ComputedStyle.line_height (c : ComputedStyle) : CssLength := c.line_height

/// Whether this box clips its content (`overflow: hidden`), which paint turns into a clip push.
pub def ComputedStyle.overflow (c : ComputedStyle) : CssOverflow := c.overflow

/// The background colour, packed RGB, or `color_none` for no declared background.
///
/// A box with no background paints nothing for its own rect -- not white, not transparent. Paint
/// makes that decision (`paint.mo`), so this accessor stays a plain read: "the sheet declared no
/// background" and "the sheet declared the background the page has" are different answers, and
/// `color_none` is the only one that says the first.
pub def ComputedStyle.background (c : ComputedStyle) : I64 := c.background

/// The text colour, packed RGB, or `color_none` for no declared colour.
pub def ComputedStyle.color (c : ComputedStyle) : I64 := c.color
