/// The measure / distribute / arrange solver.
///
/// Three passes over a `LayoutSpec`, in the order the plan's §2 describes:
///
///   1. **`measure`** (top down, under `Limits`). A container walks its
///      children and sums: a `leaf` reports its own intrinsic size, clamped
///      into the limits it was offered.
///   2. **distribute**. Main-axis space left after the `fixed` and `shrink`
///      children goes to the flexible ones by weight -- `fill` counts 1,
///      `fill_portion n` counts `n` (the plan's "cumulative-weight split",
///      carried from tui's integer cells to `F64`).
///   3. **arrange** (bottom up). Each child gets a slot; `Justify` places the
///      slots on the main axis and `Align` places each child inside its slot;
///      `gap` and `padding` are applied; `wrap` starts a new line once the
///      next child would overflow the main axis.
///
/// The result is a `LayoutNode` tree of ABSOLUTE rects, which is what
/// hit-testing, damage tracking and Monax's renderers consume. The solver
/// knows nothing about elements, messages or themes, and imports neither.
use lib::types {
    Align, Axis, Edges, Justify, LayoutNode, LayoutSpec, LayoutStyle, Length, Limits, Rect, Size,
    Axis.cross, Axis.main, Axis.size,
}

// ═══ The zipped child ═══
//
// Measure, wrap and arrange all need "this child, and the size measure gave
// it" TOGETHER. Zipping once, up front, is what stops the three passes from
// disagreeing about which size belongs to which child -- the bug that made an
// earlier single-list version pair the wrong intrinsic with a wrapped second
// line.

/// One child, with the size `measure` reported for it under its parent's
/// content limits.
///
/// Named `LineItem`, not `Item`: the name is PRIVATE to this module, but the test driver's
/// whole-program qualifier sees every declaration in the program, including private ones, and
/// refuses a bare name that two modules declare. `motes/css`'s `Item` (a stylesheet item) is
/// reachable from any mote that consumes the cascade, so a second `Item` here made that
/// consumer fail to elaborate with a diagnostic pointing at `css`, not at this type. Same
/// class of collision as this workspace's documented bare-name hazards; the private side is
/// the one to rename, since nothing outside this module can name it anyway.
struct LineItem {
    spec : LayoutSpec,
    size : Size,
}

/// One child and its measured size. A named builder rather than a bare struct
/// literal at the `List.cons` site: an unannotated literal in argument
/// position is the shape the self-hosted compiler lowers wrongly (`List.cons`
/// then has no field `size`), and a def with a declared return type is the
/// documented workaround.
def mk_item (spec : LayoutSpec) (size : Size) : LineItem :=
    { spec := spec, size := size }

#[terminating]
def zip_items (children : List LayoutSpec) (sizes : List Size) : List LineItem :=
    match children {
        List.empty => List.empty,
        List.cons child rest =>
            match sizes {
                List.empty => List.empty,
                List.cons here rest_sizes =>
                    List.cons (mk_item child here) (zip_items rest rest_sizes),
            },
    }

#[terminating]
def item_main (axis : Axis) (items : List LineItem) : F64 :=
    match items {
        List.empty => 0.0,
        List.cons i rest => Axis.main axis i.size + item_main axis rest,
    }

#[terminating]
def item_largest_cross (axis : Axis) (items : List LineItem) : F64 :=
    match items {
        List.empty => 0.0,
        List.cons i rest => F64.max (Axis.cross axis i.size) (item_largest_cross axis rest),
    }

#[terminating]
def item_lengths (axis : Axis) (items : List LineItem) : List Length :=
    match items {
        List.empty => List.empty,
        List.cons i rest => List.cons (spec_length axis i.spec) (item_lengths axis rest),
    }

/// `a <= b`. `I64` spells the strict comparisons only (`I64.lt`/`I64.gt`), so
/// "at most" is the negation of "greater than" here rather than a new native.
def le (a : I64) (b : I64) : Bool := Bool.not (I64.gt a b)

/// `(n - 1) * gap`: the space between `n` children, which is none for one.
def interior_gap (count : I64) (gap : F64) : F64 :=
    if le count 1i64 then 0.0 else gap * I64.to_f64 (count - 1i64)

// ═══ 1. Measure ═══

/// The intrinsic size `spec` reports under `limits`.
///
/// A `leaf` answers its own size clamped into the limits on both axes: a
/// widget that cannot shrink below 40 px of text still reports 40, and a
/// parent offering 20 gets 20 back so its own sum stays inside the window it
/// was given.
///
/// A `flex` container sums its children along the main axis (plus the gaps
/// between them) and takes the largest cross extent, then applies its own
/// padding and clamps. Under `wrap` the main extent is instead the widest
/// LINE, which is what makes a wrapping row report the width of its container
/// rather than the sum of everything in it.
///
/// An `overlay` container takes the largest child on both axes: its children
/// are stacked, so its size is the union of theirs.
#[terminating]
pub def measure (spec : LayoutSpec) (limits : Limits) : Size :=
    match spec {
        LayoutSpec.leaf intrinsic =>
            { width := F64.clamp limits.min.width limits.max.width intrinsic.width,
                height := F64.clamp limits.min.height limits.max.height intrinsic.height },
        LayoutSpec.flex style children => measure_flex style children limits,
        LayoutSpec.overlay children => measure_overlay children limits,
        LayoutSpec.sized padding width height child =>
            measure_sized2 (sized_parts spec) limits,
        LayoutSpec.box width height intrinsic => measure_box width height intrinsic limits,
        // A split fills the axis it runs on and measures its panes on the other one, so a
        // splitter in a column is as tall as its taller pane and as wide as the column.
        LayoutSpec.split axis size grip first second =>
            measure_split axis size grip first second limits,
    }

/// A split's measured size: `fill` on its own axis, the larger pane on the cross axis.
#[terminating]
def measure_split (axis : Axis) (size : F64) (grip : F64) (first : LayoutSpec)
    (second : LayoutSpec) (limits : Limits) : Size :=
    let a : Size := measure first (Limits.loose limits.max) in
    let b : Size := measure second (Limits.loose limits.max) in
    let cross : F64 := F64.max (Axis.cross axis a) (Axis.cross axis b) in
    let main : F64 := Axis.main axis limits.max in
    Axis.size axis main cross

/// A `sized` box: its child's intrinsic size, overridden by a `fixed` length on
/// either axis. `fill`/`shrink` leave that axis to the child, because the
/// PARENT's distribution pass decides what `fill` means -- `measure` cannot
/// know the container the box will be placed in.
/// A `sized` box's four fields, as one value. Every arm that needs them takes
/// this instead of a 4-field positional pattern (the style ratchet's rule).
struct SizedParts {
    padding : Edges,
    width : Length,
    height : Length,
    child : LayoutSpec,
}

#[terminating]
pub def sized_parts (spec : LayoutSpec) : SizedParts :=
    match spec {
        LayoutSpec.sized padding width height child =>
            mk_sized_parts padding width height child,
        _ => mk_sized_parts Edges.zero Length.shrink Length.shrink (LayoutSpec.leaf Size.zero),
    }

def mk_sized_parts (padding : Edges) (width : Length) (height : Length) (child : LayoutSpec)
    : SizedParts :=
    { padding := padding, width := width, height := height, child := child }

#[terminating]
def measure_sized2 (parts : SizedParts) (limits : Limits) : Size :=
    measure_sized parts.padding parts.width parts.height parts.child limits

#[terminating]
def measure_sized (padding : Edges) (width : Length) (height : Length) (child : LayoutSpec)
    (limits : Limits) : Size :=
    let content : Size :=
        { width := F64.max 0.0 (limits.max.width - Axis.main_insets Axis.horizontal padding),
            height := F64.max 0.0 (limits.max.height - Axis.main_insets Axis.vertical padding) } in
    let inner : Size := measure child (Limits.loose content) in
    { width := F64.clamp limits.min.width limits.max.width
        (measured_extent width limits.max.width (inner.width + Axis.main_insets Axis.horizontal padding)),
        height := F64.clamp limits.min.height limits.max.height
            (measured_extent height limits.max.height (inner.height + Axis.main_insets Axis.vertical padding)) }

/// A `box`: its intrinsic size, overridden by a `fixed` length per axis.
#[terminating]
def measure_box (width : Length) (height : Length) (intrinsic : Size) (limits : Limits)
    : Size :=
    { width := F64.clamp limits.min.width limits.max.width
        (measured_extent width limits.max.width intrinsic.width),
        height := F64.clamp limits.min.height limits.max.height
            (measured_extent height limits.max.height intrinsic.height) }

/// `fixed px` answers `px`; every other `Length` answers the child's own size.
///
/// The ARRANGE pass uses this: a `fill` axis is the PARENT's decision, and
/// `sized_area` leaves the padded extent in place for it.
pub def fixed_or (length : Length) (intrinsic : F64) : F64 :=
    match length { Length.fixed px => px, _ => intrinsic }

/// The extent a MEASURE pass reports for one axis.
///
/// `fill` and `fill_portion` mean "occupy the space offered" on the axis they
/// name, including the CROSS axis: a `box (fill) (fixed 24)` inside a column is
/// a full-width slider, even under `align_start`. Reporting only the intrinsic
/// size here is what made every slider a 0-wide track and every divider a dot.
///
/// An unbounded maximum cannot be a size, so it falls back to the intrinsic
/// extent. `shrink` keeps the intrinsic extent, which is the child's own
/// answer.
pub def measured_extent (length : Length) (available : F64) (intrinsic : F64) : F64 :=
    match length {
        Length.fixed px => px,
        Length.shrink => intrinsic,
        Length.fill => if F64.is_finite available then available else intrinsic,
        Length.fill_portion _ => if F64.is_finite available then available else intrinsic,
    }

#[terminating]
def measure_overlay (children : List LayoutSpec) (limits : Limits) : Size :=
    match children {
        List.empty => Size.zero,
        List.cons child rest =>
            let here : Size := measure child limits in
            let there : Size := measure_overlay rest limits in
            { width := F64.max here.width there.width,
                height := F64.max here.height there.height },
    }

#[terminating]
def measure_children (children : List LayoutSpec) (limits : Limits) : List Size :=
    match children {
        List.empty => List.empty,
        List.cons child rest => List.cons (measure child limits) (measure_children rest limits),
    }

/// A flex container's own size. `Limits.max` is what `wrap` breaks against:
/// the padding comes off the window first and is added back at the end.
#[terminating]
pub def measure_flex (style : LayoutStyle) (children : List LayoutSpec) (limits : Limits)
    : Size :=
    let axis : Axis := style.axis in
    let inner_max : Size := content_max axis style.padding limits in
    let items : List LineItem := measure_items children (Limits.loose inner_max) in
    let count : I64 := List.length items in
    let lines : List (List LineItem) :=
        if style.wrap then lines_of axis (Axis.main axis inner_max) items
        else List.cons items List.empty in
    let total_main : F64 :=
        if style.wrap
        then widest_line_main axis style.gap lines
        else item_main axis items + interior_gap count style.gap in
    let total_cross : F64 :=
        if style.wrap
        then lines_cross axis style.gap lines
        else item_largest_cross axis items in
    let raw : Size :=
        Axis.size axis
            (total_main + Axis.main_insets axis style.padding)
            (total_cross + Axis.cross_insets axis style.padding) in
    { width := F64.clamp limits.min.width limits.max.width raw.width,
        height := F64.clamp limits.min.height limits.max.height raw.height }

/// Measure each child and keep its size, in one pass.
#[terminating]
def measure_items (children : List LayoutSpec) (limits : Limits) : List LineItem :=
    match children {
        List.empty => List.empty,
        List.cons child rest =>
            List.cons (mk_item child (measure child limits)) (measure_items rest limits),
    }

/// The content box `limits` leaves after `padding`, as a maximum size.
def content_max (axis : Axis) (padding : Edges) (limits : Limits) : Size :=
    Axis.size axis
        (F64.max 0.0 (Axis.main axis limits.max - Axis.main_insets axis padding))
        (F64.max 0.0 (Axis.cross axis limits.max - Axis.cross_insets axis padding))

// ═══ Lines ═══
//
// A non-wrapping container has exactly one line; a wrapping one splits its
// children greedily at `limit`. A child wider than the whole line still gets a
// line of its own -- it cannot be split -- which is why the split tests
// `used + here > limit` rather than looking at `here` alone.

/// The children split into lines that fit `limit` on the main axis.
#[terminating]
pub def lines_of (axis : Axis) (limit : F64) (items : List LineItem) : List (List LineItem) :=
    match items {
        List.empty => List.empty,
        List.cons first rest =>
            let split : Pair (List LineItem) (List LineItem) :=
                take_line axis rest limit (Axis.main axis first.size) (List.cons first List.empty) in
            match split {
                Pair.pair line remaining =>
                    List.cons (List.reverse line) (lines_of axis limit remaining),
            },
    }

/// Grow one line greedily. `line` is the line so far, REVERSED so that
/// appending is O(1); `used` is its main extent, gaps not yet counted.
#[terminating]
def take_line (axis : Axis) (items : List LineItem) (limit : F64) (used : F64)
    (line : List LineItem) : Pair (List LineItem) (List LineItem) :=
    match items {
        List.empty => Pair.pair line List.empty,
        List.cons item rest =>
            let next : F64 := used + Axis.main axis item.size in
            if F64.gt next limit
            then Pair.pair line items
            else take_line axis rest limit next (List.cons item line),
    }

#[terminating]
def widest_line_main (axis : Axis) (gap : F64) (lines : List (List LineItem)) : F64 :=
    match lines {
        List.empty => 0.0,
        List.cons line rest =>
            let here : F64 := item_main axis line + interior_gap (List.length line) gap in
            F64.max here (widest_line_main axis gap rest),
    }

#[terminating]
def lines_cross (axis : Axis) (gap : F64) (lines : List (List LineItem)) : F64 :=
    match lines {
        List.empty => 0.0,
        List.cons line rest =>
            let here : F64 := item_largest_cross axis line in
            match rest {
                List.empty => here,
                List.cons _ _ => here + gap + lines_cross axis gap rest,
            },
    }

// ═══ 2. Distribute ═══

/// The `Length` a child reports for itself.
///
/// A `leaf` is `shrink`: it takes exactly the intrinsic size `measure`
/// reported, which is the whole point of a leaf carrying one. A `flex`
/// container is `fill`: it is a layout, so it claims the space its parent
/// offers (its own contents then distribute inside it). An `overlay` is
/// `shrink` for the same reason a leaf is -- it is sized by its largest child.
///
/// This is the hook that lets one `LayoutSpec` ADT carry both Canopy's
/// elements and Monax's components without either declaring a separate style
/// channel: flexibility is a property of the SPEC's shape, not of a tag.
pub def spec_length (axis : Axis) (spec : LayoutSpec) : Length :=
    match spec {
        LayoutSpec.leaf _ => Length.shrink,
        LayoutSpec.flex _ _ => Length.fill,
        LayoutSpec.overlay _ => Length.shrink,
        LayoutSpec.sized padding width height child =>
            match axis { Axis.horizontal => width, Axis.vertical => height },
        LayoutSpec.box width height _ =>
            match axis { Axis.horizontal => width, Axis.vertical => height },
        // A split is flexible on EVERY axis, so all five fields are read and none is
        // needed: named rather than wildcarded, so a reader can see that this is a
        // deliberate reading rather than a pattern nobody finished.
        LayoutSpec.split _axis _size _grip _first _second => Length.fill,
    }

/// The weight a `Length` contributes to its line: `fill` is one part,
/// `fill_portion n` is `n`. Zero for the non-flexible forms.
pub def weight_of (length : Length) : I64 :=
    match length {
        Length.fill => 1i64,
        Length.fill_portion n => n,
        _ => 0i64,
    }

#[terminating]
def total_weight (lengths : List Length) : I64 :=
    match lengths {
        List.empty => 0i64,
        List.cons l rest => I64.add (weight_of l) (total_weight rest),
    }

/// The space a `fixed` child takes, summed. `fixed` wins over everything,
/// including the space left: a container can be over-subscribed.
#[terminating]
def sum_fixed (lengths : List Length) : F64 :=
    match lengths {
        List.empty => 0.0,
        List.cons l rest =>
            let here : F64 := match l { Length.fixed px => px, _ => 0.0 } in
            here + sum_fixed rest,
    }

/// What a `shrink` child takes: its intrinsic main extent, capped at the
/// content box so a too-wide leaf cannot push its siblings out of the
/// container. Bounded by the content box rather than the leftover, because
/// every `shrink` child on a line gets its own intrinsic size.
pub def shrink_extent (intrinsic_main : F64) (content_main : F64) : F64 :=
    F64.max 0.0 (F64.min intrinsic_main content_main)

/// One flexible child's share of `leftover`: `leftover * weight / total`.
/// With `total` at zero (nobody is flexible) the answer is zero.
pub def flex_share (leftover : F64) (weight : I64) (total : I64) : F64 :=
    if le total 0i64
    then 0.0
    else leftover * I64.to_f64 weight / I64.to_f64 total

/// The main extent one child gets, given its own `Length`, the content box and
/// the line's remaining flexible space and total weight.
pub def allocate_with (length : Length) (intrinsic_main : F64) (content_main : F64)
    (leftover : F64) (total : I64) : F64 :=
    match length {
        Length.fixed px => px,
        Length.shrink => shrink_extent intrinsic_main content_main,
        Length.fill => flex_share leftover 1i64 total,
        Length.fill_portion n => flex_share leftover n total,
    }

/// The space the flexible children share: the content box minus the gaps, the
/// `fixed` sizes and the `shrink` sizes. Clamped at zero, so an
/// over-subscribed line distributes nothing rather than a negative amount.
///
/// The plan calls this the "cumulative-weight split" (tui's
/// `layout_walk`/`layout_walk_flex`, `motes/tui/src/layout.mo:93-102`). In
/// cells that trick hands the integer-division remainder to the LAST flexible
/// child; here each share is `leftover * weight / total` as an `F64`, so the
/// shares sum to `leftover` up to floating-point representation and there is
/// no remainder to place.
pub def leftover_for_flex (axis : Axis) (content_main : F64) (gap : F64)
    (items : List LineItem) : F64 :=
    let count : I64 := List.length items in
    let reserved : F64 := sum_fixed (item_lengths axis items) in
    let used : F64 := reserved + shrink_sum axis content_main items in
    F64.max 0.0 (content_main - used - interior_gap count gap)

/// Sum of the `shrink` children's extents, each capped by the content box.
#[terminating]
def shrink_sum (axis : Axis) (content_main : F64) (items : List LineItem) : F64 :=
    match items {
        List.empty => 0.0,
        List.cons i rest =>
            match spec_length axis i.spec {
                Length.shrink =>
                    shrink_extent (Axis.main axis i.size) content_main
                        + shrink_sum axis content_main rest,
                _ => shrink_sum axis content_main rest,
            },
    }

// ═══ 3. Arrange ═══

/// Lay `spec` out inside `area` and return the absolute tree.
///
/// `area` is the box this node occupies, padding INCLUDED: the solver applies
/// the container's own padding to get the content box its children live in,
/// so a caller never has to pad before calling.
#[terminating]
pub def layout (spec : LayoutSpec) (area : Rect) : LayoutNode :=
    match spec {
        LayoutSpec.leaf _ => { bounds := area, children := List.empty },
        LayoutSpec.flex style children => layout_flex style children area,
        LayoutSpec.overlay children =>
            { bounds := area, children := layout_all children area },
        LayoutSpec.sized padding width height child =>
            { bounds := area,
                children := List.cons (layout child (sized_area area padding width height))
                    List.empty },
        LayoutSpec.box width height intrinsic => { bounds := area, children := List.empty },
        LayoutSpec.split axis size grip first second =>
            layout_split axis size grip first second area,
    }

/// A split: two children, the first `size` units long from the near edge, the second
/// starting one `grip` further along and filling the rest. Both take the full cross extent.
#[terminating]
def layout_split (axis : Axis) (size : F64) (grip : F64) (first : LayoutSpec)
    (second : LayoutSpec) (area : Rect) : LayoutNode :=
    let head : Rect := Rect.take_main area axis size in
    let tail : Rect := Rect.offset_axis (Rect.take_main area axis size) axis grip in
    let tail2 : Rect := tail_fill area axis tail in
    let kids : List LayoutNode :=
        List.cons (layout first head) (List.cons (layout second tail2) List.empty) in
    let node : LayoutNode := { bounds := area, children := kids } in
    node

/// The rest of `area` along `axis`, starting where `tail` starts.
def tail_fill (area : Rect) (axis : Axis) (tail : Rect) : Rect :=
    let start : F64 := Axis.main axis (rect_size tail) in
    let whole : F64 := Axis.main axis (rect_size area) in
    let rest : F64 := F64.max 0.0 (whole - start) in
    Rect.take_main (Rect.offset_axis area axis start) axis rest

#[terminating]
def layout_all (children : List LayoutSpec) (area : Rect) : List LayoutNode :=
    match children {
        List.empty => List.empty,
        List.cons child rest =>
            List.cons (layout child area) (layout_all rest area),
    }

/// The area a `sized` box gives its child: the padded box, shrunk to the box's
/// OWN `fixed` extent on each axis.
///
/// The measure pass already honoured `fixed` (`measure_sized`), but the arrange
/// pass did not -- it padded the parent's area and handed it straight down. So a
/// `container` with `fixed 200` measured 200 in its parent's layout and then gave
/// its child the whole 400, which is why a slider inside one reported a 400-wide
/// track and mapped every pointer position to the wrong value. Found by a widget
/// test that presses in the middle of a `fixed 200` track and expects 50 %.
///
/// A `shrink`/`fill` axis is left at the padded extent: the parent's distribution
/// has already decided what those mean (`measure` cannot know, which is what the
/// note on `measure_sized` says).
pub def sized_area (area : Rect) (padding : Edges) (width : Length) (height : Length) : Rect :=
    let padded : Rect := Rect.pad area padding in
    let w : F64 := fixed_or width padded.width in
    let h : F64 := fixed_or height padded.height in
    { x := padded.x, y := padded.y, width := w, height := h }

/// A flex container: split into lines, then distribute and arrange each line,
/// stacking the lines on the cross axis.
pub def layout_flex (style : LayoutStyle) (children : List LayoutSpec) (area : Rect)
    : LayoutNode :=
    let axis : Axis := style.axis in
    let content : Rect := Rect.pad area style.padding in
    let items : List LineItem :=
        zip_items children (measure_children children (Limits.loose (rect_size content))) in
    let limit : F64 := Axis.main axis (rect_size content) in
    let lines : List (List LineItem) :=
        if style.wrap then lines_of axis limit items else List.cons items List.empty in
    { bounds := area, children := arrange_lines axis style content lines }

def rect_size (r : Rect) : Size := { width := r.width, height := r.height }

/// Arrange each line, advancing the cross-axis cursor by each line's own cross
/// extent plus the gap.
///
/// A line's cross extent is `flex_line_cross`: the container's whole content
/// box when it does not wrap (one line, `Align` places children against the
/// full height), and the line's own largest child when it does (each line is
/// its own band, and a taller band must not stretch a shorter one).
#[terminating]
def arrange_lines (axis : Axis) (style : LayoutStyle) (content : Rect)
    (lines : List (List LineItem)) : List LayoutNode :=
    arrange_lines_go axis style content 0.0 lines

#[terminating]
def arrange_lines_go (axis : Axis) (style : LayoutStyle) (content : Rect) (offset : F64)
    (lines : List (List LineItem)) : List LayoutNode :=
    match lines {
        List.empty => List.empty,
        List.cons line rest =>
            let line_cross : F64 := flex_line_cross axis style content line in
            let strip : Rect := line_strip axis content offset line_cross in
            let here : List LayoutNode := arrange_line axis style strip line in
            let next_offset : F64 :=
                match rest {
                    List.empty => offset,
                    List.cons _ _ => offset + line_cross + style.gap,
                } in
            List.append here (arrange_lines_go axis style content next_offset rest),
    }

/// The cross extent one line occupies (see `arrange_lines`).
pub def flex_line_cross (axis : Axis) (style : LayoutStyle) (content : Rect)
    (line : List LineItem) : F64 :=
    if style.wrap
    then item_largest_cross axis line
    else Axis.cross axis (rect_size content)

/// A `cross`-tall strip of `content`, `offset` along the cross axis.
def line_strip (axis : Axis) (content : Rect) (offset : F64) (cross : F64) : Rect :=
    match axis {
        horizontal =>
            { x := content.x, y := content.y + offset, width := content.width, height := cross },
        vertical =>
            { x := content.x + offset, y := content.y, width := cross, height := content.height },
    }

/// Place one line's children: distribute the main axis, then walk the slots.
pub def arrange_line (axis : Axis) (style : LayoutStyle) (area : Rect)
    (items : List LineItem) : List LayoutNode :=
    let content_main : F64 := Axis.main axis (rect_size area) in
    let leftover : F64 := leftover_for_flex axis content_main style.gap items in
    let total : I64 := total_weight (item_lengths axis items) in
    let extents : List F64 :=
        allocated axis content_main leftover total items in
    let used : F64 :=
        sum_list extents + interior_gap (List.length items) style.gap in
    let count : I64 := List.length items in
    let free : F64 := F64.max 0.0 (content_main - used) in
    let lead : F64 := justify_lead style.justify count free in
    let step : F64 := justify_step style.justify count free style.gap in
    place_items axis style area items extents lead step

#[terminating]
def allocated (axis : Axis) (content_main : F64) (leftover : F64) (total : I64)
    (items : List LineItem) : List F64 :=
    match items {
        List.empty => List.empty,
        List.cons i rest =>
            let here : F64 :=
                allocate_with (spec_length axis i.spec) (Axis.main axis i.size) content_main leftover total in
            List.cons here (allocated axis content_main leftover total rest),
    }

#[terminating]
def sum_list (xs : List F64) : F64 :=
    match xs {
        List.empty => 0.0,
        List.cons x rest => x + sum_list rest,
    }

/// The first child's main-axis offset. `Justify` distributes the space NOBODY
/// claimed, so a container whose children eat all of it starts at zero
/// whatever the mode.
pub def justify_lead (justify : Justify) (count : I64) (free : F64) : F64 :=
    match justify {
        Justify.start => 0.0,
        Justify.end_ => free,
        Justify.center => free / 2.0,
        Justify.space_between => 0.0,
        Justify.space_around =>
            if le count 0i64 then 0.0 else free / (I64.to_f64 count * 2.0),
    }

/// The advance between two children's leading edges: the style's `gap` plus
/// whatever `Justify` adds.
///
/// `space_between` spends the whole `free` on the `count - 1` INTERIOR gaps;
/// `space_around` spends it on all `count` gaps, half of which lands at each
/// end through `justify_lead`.
pub def justify_step (justify : Justify) (count : I64) (free : F64) (gap : F64) : F64 :=
    match justify {
        Justify.space_between =>
            if le count 1i64 then 0.0 else gap + free / I64.to_f64 (count - 1i64),
        Justify.space_around =>
            if le count 0i64 then gap else gap + free / I64.to_f64 count,
        _ => gap,
    }

/// Where a child of cross extent `own` sits in a strip of cross extent
/// `available`.
pub def cross_offset_of (align : Align) (own : F64) (available : F64) : F64 :=
    match align {
        Align.align_start => 0.0,
        Align.align_center => F64.max 0.0 ((available - own) / 2.0),
        Align.align_end => F64.max 0.0 (available - own),
        Align.stretch => 0.0,
    }

/// The cross extent a child occupies: the whole strip under `stretch`, its own
/// otherwise.
pub def cross_extent_of (align : Align) (own : F64) (available : F64) : F64 :=
    match align {
        Align.stretch => available,
        _ => own,
    }

#[terminating]
def place_items (axis : Axis) (style : LayoutStyle) (area : Rect) (items : List LineItem)
    (extents : List F64) (cursor : F64) (step : F64) : List LayoutNode :=
    match items {
        List.empty => List.empty,
        List.cons i rest =>
            match extents {
                List.empty => List.empty,
                List.cons main rest_e =>
                    let available : F64 := Axis.cross axis (rect_size area) in
                    let own_cross : F64 :=
                        cross_extent_of style.align (Axis.cross axis i.size) available in
                    let cross : F64 := cross_offset_of style.align own_cross available in
                    let slot : Rect := rect_in axis area cursor cross main own_cross in
                    List.cons (layout i.spec slot)
                        (place_items axis style area rest rest_e (cursor + main + step) step),
            },
    }

/// A rect inside `area`, `main`/`cross` offsets along `axis`, with the given
/// extents. The axis-aware counterpart of `Axis.point`.
/// A `sized` box's slot, with its child padded inside it.
#[terminating]
def sized_layout (parts : SizedParts) (area : Rect) : LayoutNode :=
    { bounds := area,
        children := List.cons (layout parts.child (Rect.pad area parts.padding)) List.empty }

pub def rect_in (axis : Axis) (area : Rect) (main_offset : F64) (cross_offset : F64)
    (main_size : F64) (cross_size : F64) : Rect :=
    match axis {
        horizontal =>
            { x := area.x + main_offset, y := area.y + cross_offset,
                width := main_size, height := cross_size },
        vertical =>
            { x := area.x + cross_offset, y := area.y + main_offset,
                width := cross_size, height := main_size },
    }
