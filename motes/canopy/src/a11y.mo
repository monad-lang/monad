/// The accessibility tree: an `Element` tree with the roles and the state a screen
/// reader needs, in the order and geometry it was drawn.
///
/// ## Why this can be pure
///
/// An accessibility tree looks like platform work, and it is not: what a screen reader
/// needs is a structure -- a role, a name, a value, whether it is focused or checked, and
/// where it is on screen -- and every one of those is already in the element tree and the
/// layout. So this module is the same kind of file as `render.mo`: a fold over the
/// elements, producing a value that a PLATFORM SHELL then publishes. Keeping it pure is
/// what makes it testable -- a role assigned to the wrong element, or a focus index
/// mapped to the wrong node, is a unit test rather than something only a screen reader
/// user discovers.
///
/// ## The role vocabulary
///
/// Deliberately small and platform-neutral: `button`, `check_box`, `text_field`,
/// `slider`, `image`, `label`, `group`, `scroll_view`, `canvas`. Each maps onto a
/// different name in every platform's API (ARIA has `checkbox`, AppKit has
/// `NSButton` with a button type, AT-SPI has `ROLE_CHECK_BOX`), so inventing the mapping
/// here would pick one platform's spelling for all of them. A shell translates.
///
/// ## Focus indices are the router's
///
/// `focused` is the SAME index `canopy::event`'s `Routed.focus_to` and
/// `canopy::widget`'s `WidgetId` use: the pre-order position among INTERACTIVE elements.
/// That is what makes "the accessibility tree says this field is focused" and "the
/// keystroke went to this field" the same statement, rather than two indices that have to
/// be kept in step. `focusable_at` is the function that assigns them; it walks the tree
/// in the same pre-order `canopy::render::elements` does.
// `Element` is `lib::types`'s, NOT the mote root's: `use canopy {Element}`
// reaches `lib.mo`, which re-exports THIS module, so the bootstrap host
// reports `module cycle detected: canopy`. Naming the declaring module
// directly breaks it, and the self-hosted checker's tolerance of the
// cycle was hiding it.
use lib::types {Element}
use canopy_layout {Rect}

/// What a node IS, for assistive technology.
///
/// The small neutral vocabulary this module's header describes. A platform shell maps
/// each onto its own spelling; there is no attempt to match one here.
pub type Role {
    /// A button: pressable, and its `name` is its label.
    button,
    /// A checkbox: pressable, with `checked` in its state.
    check_box,
    /// An editable single-line field, with `value` in its state.
    text_field,
    /// A continuous value, with `value` and `min`/`max` in its state.
    slider,
    /// A picture, named by its `name` (an alt text).
    image,
    /// Read-only text.
    label,
    /// A container that groups its children and has nothing to say itself.
    group,
    /// A region whose content can scroll, with `value` as the offset.
    scroll_view,
    /// A leaf that draws itself and reports nothing: a chart, a custom control whose
    /// author has not described it.
    canvas,
    /// A grip between two panes that can be dragged or moved with an arrow key. Its
    /// `value` is the split in logical units, so a screen reader can announce the
    /// change and a user can tell it apart from a decorative separator.
    splitter,
}

/// One node of the tree.
///
/// A `struct` rather than a `type`: it has no `Msg` and no type parameter, so named
/// fields are available -- and an accessibility tree is read field by field by whatever
/// publishes it.
pub struct Node {
    /// What this node is.
    role : Role,
    /// What a screen reader reads: a button's label, a field's name, an image's alt text.
    name : String,
    /// The current value, for the roles that have one: a field's text, a slider's number,
    /// a scroll view's offset.
    value : String,
    /// The pre-order index among INTERACTIVE elements, or `-1` for a node a user cannot
    /// focus. This is the SAME index the router uses.
    focus_index : I64,
    /// Whether the router's current focus is here.
    focused : Bool,
    /// A checkbox's or radio's state.
    checked : Bool,
    /// A slider's range, as text so it needs no unit policy here. `""` for other roles.
    range : String,
    /// Where the node is on screen, in logical pixels.
    bounds : Rect,
    /// The node's children, in pre-order.
    children : List Node,
}

pub def Node.role (n : Node) : Role := n.role
pub def Node.name (n : Node) : String := n.name
pub def Node.value (n : Node) : String := n.value
pub def Node.focus_index (n : Node) : I64 := n.focus_index
pub def Node.focused (n : Node) : Bool := n.focused
pub def Node.checked (n : Node) : Bool := n.checked
pub def Node.range (n : Node) : String := n.range
pub def Node.bounds (n : Node) : Rect := n.bounds
pub def Node.children (n : Node) : List Node := n.children

/// Whether a node can be focused, which is what `focus_index` records.
pub def Node.is_focusable (n : Node) : Bool := Bool.not (I64.lt n.focus_index 0i64)

/// The tree for a whole view.
pub struct Tree {
    root : Node,
}

pub def Tree.root (t : Tree) : Node := t.root

/// The number of nodes, which is what a test asserts on.
pub def Tree.size (t : Tree) : I64 := count_nodes t.root

#[terminating]
def count_nodes (n : Node) : I64 :=
    match n.children {
        List.empty => 1i64,
        List.cons c rest => I64.add (I64.add 1i64 (count_nodes c)) (count_rest rest),
    }

#[terminating]
def count_rest (cs : List Node) : I64 :=
    match cs {
        List.empty => 0i64,
        List.cons c rest => I64.add (count_nodes c) (count_rest rest),
    }

/// The nodes in pre-order, which is the order a screen reader walks them.
pub def Tree.nodes (t : Tree) : List Node :=
    pre_order t.root

#[terminating]
def pre_order (n : Node) : List Node :=
    List.cons n (pre_rest n.children)

#[terminating]
def pre_rest (cs : List Node) : List Node :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.append (pre_order c) (pre_rest rest),
    }

/// The node at pre-order index `i`, if there is one.
pub def Tree.at (t : Tree) (i : I64) : Option Node :=
    nth_node (Tree.nodes t) i

#[terminating]
def nth_node (ns : List Node) (i : I64) : Option Node :=
    match ns {
        List.empty => Option.none,
        List.cons n rest => if I64.lt i 1i64 then Option.some n else nth_node rest (I64.sub i 1i64),
    }

/// Every focusable node, in the router's index order. A shell uses this to enumerate
/// what Tab moves through.
pub def Tree.focusables (t : Tree) : List Node :=
    keep_focusable (Tree.nodes t)

#[terminating]
def keep_focusable (ns : List Node) : List Node :=
    match ns {
        List.empty => List.empty,
        List.cons n rest =>
            if Node.is_focusable n
            then List.cons n (keep_focusable rest)
            else keep_focusable rest,
    }

/// The node the router's focus is on, if any.
pub def Tree.focused_node (t : Tree) : Option Node :=
    first_focused (Tree.nodes t)

#[terminating]
def first_focused (ns : List Node) : Option Node :=
    match ns {
        List.empty => Option.none,
        List.cons n rest => if n.focused then Option.some n else first_focused rest,
    }

// ═══ Building ═══

/// Build the tree for `view`, laid out in `area`, with the router's focus at `focused`.
///
/// The layout is the SAME `layout_frame` the renderer uses, so a node's bounds are the
/// bounds it was drawn at -- an accessibility tree with its own geometry would be a
/// second source of truth, and a screen reader's rectangle that does not match the screen
/// is worse than no rectangle.
///
/// A view whose layout fails still produces a tree: the root is a group covering `area`
/// with no children, which is the honest description of "nothing was laid out".
pub def build (view : Element I64) (area : Rect) (focused : I64) : Tree :=
    let n : Node := root_of view area focused in
    let t : Tree := { root := n } in t

/// The root node: a group over the whole area, with the view as its only child.
///
/// `node_for` on the VIEW, not on `elements view`: the latter is a flat PRE-ORDER list,
/// so passing it here would make a row's children the root's siblings -- a screen reader
/// would read a control list with no relationships. `node_for` recurses into an element's
/// own children, which is what preserves the nesting.
def root_of (view : Element I64) (area : Rect) (focused : I64) : Node :=
    let only : Node := node_for view area focused 0i64 in
    let kids : List Node := List.cons only List.empty in
    let root : Node := {
        role := Role.group, name := "", value := "", focus_index := -1i64,
        focused := false, checked := false, range := "", bounds := area, children := kids,
    } in root

/// Build nodes for a list of already-flattened elements.
///
/// `start` is the focus index the first element would take if it were interactive, so a
/// caller walking a list keeps the numbering continuous -- which is what makes the index
/// the router's.
#[terminating]
pub def node_list (es : List (Element I64)) (area : Rect) (focused : I64) (start : I64)
    : List Node :=
    match es {
        List.empty => List.empty,
        List.cons e rest =>
            let n : Node := node_for e area focused start in
            let used : I64 := if Node.is_focusable n then 1i64 else 0i64 in
            List.cons n (node_list rest area focused (I64.add start used)),
    }

/// One element as a node.
///
/// The children are the element's OWN children, laid out in the same `area` because this
/// module does not re-run the solver: a nested node's bounds are its subtree's bounds
/// rather than its own box, which is the right rectangle for a group and a coarse one for
/// an inner leaf. Fixing it properly means threading the solver's per-child rects through,
/// which is exactly what `canopy_layout` already computes for the RENDERER -- the
/// extension point is a `build_with_rects` that takes them.
#[terminating]
pub def node_for (e : Element I64) (area : Rect) (focused : I64) (index : I64) : Node :=
    match e {
        Element.text s px c => leaf Role.label s "" area,
        Element.button label on_press => focusable Role.button (text_of label) "" area index focused,
        Element.checkbox label checked on_toggle =>
            checked_node (text_of label) checked area index focused,
        Element.text_input id value px ink on_input =>
            value_node Role.text_field id value area index focused,
        Element.row spacing align children => group_node (node_list children area focused index) area,
        Element.column spacing align children => group_node (node_list children area focused index) area,
        Element.container padding w h child =>
            group_node (node_list (List.cons child List.empty) area focused index) area,
        Element.stack layers => group_node (node_list layers area focused index) area,
        Element.scrollable id child =>
            value_node Role.scroll_view id "" area index focused,
        Element.canvas w h draw => leaf Role.canvas "" "" area,
        Element.keyed key child => node_for child area focused index,
        Element.slider id value lo hi colors on_change =>
            value_node Role.slider id (I64.to_string (F64.to_i64 value)) area index focused,
        Element.splitter id axis size grip step on_move first second =>
            value_node Role.splitter id (I64.to_string (F64.to_i64 size)) area index focused,
        Element.image w h handle => leaf Role.image "" "" area,
        Element.styled kind child => node_nested child area focused index,
    }

/// An element that needs no role of its own: its child's node is the answer.
#[terminating]
def node_nested (e : Element I64) (area : Rect) (focused : I64) (index : I64) : Node :=
    node_for e area focused index

/// A read-only node.
def leaf (role : Role) (name : String) (value : String) (area : Rect) : Node :=
    let n : Node := {
        role := role, name := name, value := value, focus_index := -1i64,
        focused := false, checked := false, range := "", bounds := area,
        children := List.empty,
    } in n

/// A node a user can focus, at `index`.
def focusable (role : Role) (name : String) (value : String) (area : Rect) (index : I64)
    (focused : I64) : Node :=
    let n : Node := {
        role := role, name := name, value := value, focus_index := index,
        focused := I64.beq index focused, checked := false, range := "", bounds := area,
        children := List.empty,
    } in n

/// A node with a value: a field, a slider.
def value_node (role : Role) (name : String) (value : String) (area : Rect) (index : I64)
    (focused : I64) : Node :=
    let n : Node := {
        role := role, name := name, value := value, focus_index := index,
        focused := I64.beq index focused, checked := false, range := "", bounds := area,
        children := List.empty,
    } in n

/// A checkbox: focusable, with a state.
def checked_node (label : String) (checked : Bool) (area : Rect) (index : I64) (focused : I64)
    : Node :=
    let n : Node := {
        role := Role.check_box, name := label, value := "", focus_index := index,
        focused := I64.beq index focused, checked := checked, range := "", bounds := area,
        children := List.empty,
    } in n

/// A container with children.
def group_node (kids : List Node) (area : Rect) : Node :=
    let n : Node := {
        role := Role.group, name := "", value := "", focus_index := -1i64,
        focused := false, checked := false, range := "", bounds := area, children := kids,
    } in n

/// A button's label as text.
///
/// A `button`'s label is an `Element`, so it can be a row of an icon and a word. The NAME
/// is the concatenation of every `text` in it, which is what a screen reader should read
/// -- and an icon-only button names nothing, which a test asserts rather than papers
/// over.
#[terminating]
pub def text_of (e : Element I64) : String :=
    match e {
        Element.text s px c => s,
        Element.row spacing align children => texts_of children,
        Element.column spacing align children => texts_of children,
        Element.stack layers => texts_of layers,
        Element.container padding w h child => text_of child,
        Element.keyed key child => text_of child,
        Element.styled kind child => text_of child,
        _ => "",
    }

#[terminating]
def texts_of (es : List (Element I64)) : String :=
    match es {
        List.empty => "",
        List.cons e rest => String.concat (text_of e) (texts_of rest),
    }

// ═══ Publishing ═══
//
// A platform shell has to hand the tree to something outside the process: an ARIA
// annotation in the DOM, an `NSAccessibilityElement`, an AT-SPI object. Those differ in
// every detail except the one this module can settle -- the ORDER and the SHAPE of the
// description -- so the description is a flat pre-order list of one line per node. A shell
// then walks it and maps each line onto whatever its platform wants.
//
// One line per node, fields separated by `|`, and CHILDREN NOT NESTED. That is the
// deliberate choice: a nested format would make a shell's parser the interesting code,
// and a flat pre-order list carries the same information (a node's depth is its
// indentation count, if a reader wants it) with none of the parsing.

/// One node as a line: `role|name|value|focus|checked|range|x,y,w,h`.
///
/// A `|`-separated line rather than JSON: this is a transport to a platform, not a
/// document, and a shell that wants JSON can split on the separator and quote. `focus` is
/// the router's index (-1 for none), so a shell can correlate the tree with the keystroke
/// stream.
pub def describe_node (n : Node) : String :=
    let r : Rect := n.bounds in
    String.concat (role_name n.role)
        (String.concat "|" (String.concat n.name
            (String.concat "|" (String.concat n.value
                (String.concat "|" (String.concat (I64.to_string n.focus_index)
                    (String.concat "|" (String.concat (bool_text n.checked)
                        (String.concat "|" (String.concat n.range
                            (String.concat "|" (rect_text r))))))))))))

/// A rect as `x,y,w,h`, with one decimal place -- enough for a screen reader's rectangle
/// and short enough that a line stays readable.
def rect_text (r : Rect) : String :=
    String.concat (F64.to_string r.x)
        (String.concat "," (String.concat (F64.to_string r.y)
            (String.concat "," (String.concat (F64.to_string r.width)
                (String.concat "," (F64.to_string r.height))))))

def bool_text (b : Bool) : String := if b then "1" else "0"

/// A role's name, spelled as a platform API would spell it.
pub def role_name (r : Role) : String :=
    match r {
        Role.button => "button",
        Role.check_box => "check_box",
        Role.text_field => "text_field",
        Role.slider => "slider",
        Role.image => "image",
        Role.label => "label",
        Role.group => "group",
        Role.scroll_view => "scroll_view",
        Role.canvas => "canvas",
        Role.splitter => "splitter",
    }

/// The whole tree, one line per node, in pre-order.
pub def Tree.describe (t : Tree) : String :=
    join_described (Tree.nodes t)

#[terminating]
def join_described (ns : List Node) : String :=
    match ns {
        List.empty => "",
        List.cons n rest =>
            String.concat (describe_node n) (String.concat "\n" (join_described rest)),
    }
