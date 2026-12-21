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
/// **Percentages resolve to `auto`**, and that is a decision rather than an oversight.
/// A percentage is relative to the CONTAINING BLOCK's width, which only the solver
/// knows; representing it would mean threading a containing width through every
/// measure, and that is exactly where P7 (monotone width) gets hard to state. Every
/// other unit (`rem`, `vh`, `fr`, `pt`, ...) also resolves to `auto`, which is the
/// honest answer for a v1 that does not implement them: `auto` is CSS's own "the
/// solver decides", so an unimplemented unit degrades to intrinsic sizing rather than
/// to a wrong absolute number.
///
/// The consequence worth knowing: `width: 50%` and `width: 10rem` are indistinguishable
/// from `width: auto` here. If that ever matters, `CssLength` gains a fourth
/// constructor and only this module changes.
use std::derive {derive_beq}
use std::parse {Parse.f64}
use init::string {}
use init::shared {Shared}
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
}

// The layout solver reads several fields of one node's style while arranging it
// (`cs.padding` for the content origin, `cs.width` for the box, `cs.margin` for the
// flow advance), which is ordinary code rather than a semantic duplicate -- the same
// test `types.mo`'s header applies to `Rect` and `Viewport`.
pub instance Copy ComputedStyle {
    def copy (c : ComputedStyle) : Pair ComputedStyle ComputedStyle := Pair.pair c c
}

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
        font_size := default_font_size }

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
#[terminating]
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
    else CssLength.length_auto

/// A length as its pixel value, or `fallback` for `auto`.
pub def CssLength.px_or (l : CssLength) (fallback : F64) : F64 :=
    match l {
        CssLength.length_px px => px,
        CssLength.length_auto => fallback,
    }

/// Whether the length is the solver's to decide.
pub def CssLength.is_auto (l : CssLength) : Bool :=
    match l {
        CssLength.length_px _ => Bool.false,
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
    // `Shared.read` hands the payload to the lambda, which may read it as often as the
    // two passes need.
    let source : Shared (List CssDecl) := Shared.of decls in
    Shared.read source (fn ds =>
        let size : F64 := font_size_of ds default_font_size in
        apply_decls ds size ComputedStyle.initial)

/// `decls` interpreted against `inherited_font_size`, which is what a non-root node does.
///
/// The two-argument form exists because `font-size` INHERITS: an `em` in a child's
/// declaration block resolves against the size the child inherits (so `font-size: 1.5em`
/// doubles a 16 px parent to 24 px), and only the walk knows what that is. `of_decls`
/// is the root case, where the inherited size is the document default.
pub def ComputedStyle.of_decls_inheriting (decls : List CssDecl) (inherited_font_size : F64)
    : ComputedStyle :=
    let source : Shared (List CssDecl) := Shared.of decls in
    Shared.read source (fn ds =>
        let size : F64 := font_size_of ds inherited_font_size in
        apply_decls ds size ComputedStyle.initial)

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
def apply_decl (d : CssDecl) (font_size : F64) (acc : ComputedStyle) : ComputedStyle :=
    let prop : String := CssDecl.prop d in
    let values : List Component := CssDecl.value d in
    if String.beq prop "display" then
        { display := CssDisplay.of_name (ident_of (first_value values)),
            width := acc.width,
            height := acc.height,
            margin := acc.margin,
            padding := acc.padding,
            border := acc.border,
            font_size := acc.font_size }
    else if String.beq prop "width" then
        { display := acc.display,
            width := CssLength.of_component (first_value values) font_size,
            height := acc.height,
            margin := acc.margin,
            padding := acc.padding,
            border := acc.border,
            font_size := acc.font_size }
    else if String.beq prop "height" then
        { display := acc.display,
            width := acc.width,
            height := CssLength.of_component (first_value values) font_size,
            margin := acc.margin,
            padding := acc.padding,
            border := acc.border,
            font_size := acc.font_size }
    else if String.beq prop "margin" then
        { display := acc.display,
            width := acc.width,
            height := acc.height,
            margin := edges_of values font_size,
            padding := acc.padding,
            border := acc.border,
            font_size := acc.font_size }
    else if String.beq prop "padding" then
        { display := acc.display,
            width := acc.width,
            height := acc.height,
            margin := acc.margin,
            padding := edges_of values font_size,
            border := acc.border,
            font_size := acc.font_size }
    // `border-width` and `border` both give the four widths v1 needs. `border: 1px
    // solid red` is a shorthand whose FIRST length is the width and whose remaining
    // terms are style/colour, so the width reader takes the leading values and stops
    // at the first non-length -- which is exactly `edges_of` fed the leading run.
    else if String.beq prop "border-width" then
        { display := acc.display,
            width := acc.width,
            height := acc.height,
            margin := acc.margin,
            padding := acc.padding,
            border := edges_of values font_size,
            font_size := acc.font_size }
    else if String.beq prop "border" then
        { display := acc.display,
            width := acc.width,
            height := acc.height,
            margin := acc.margin,
            padding := acc.padding,
            border := edges_of (leading_lengths values) font_size,
            font_size := acc.font_size }
    else if String.beq prop "font-size" then
        // Already folded in by `font_size_of`; keeping the field in step matters for a
        // caller that inspects the style rather than laying it out.
        { display := acc.display,
            width := acc.width,
            height := acc.height,
            margin := acc.margin,
            padding := acc.padding,
            border := acc.border,
            font_size := font_size }
    else acc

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
